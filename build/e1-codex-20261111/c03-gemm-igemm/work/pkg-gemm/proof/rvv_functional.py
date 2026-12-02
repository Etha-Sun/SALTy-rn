#!/usr/bin/env python3
"""Annotate the original RVV C body with full values and output progress.
Preparation is not a body proof. All source tokens must remain unchanged.
"""
import argparse,hashlib,json,pathlib,re,subprocess,sys,time
PKG=pathlib.Path(__file__).resolve().parents[1];sys.path.insert(0,str(PKG/'proof/lib'));from prepare_neon import tokens
def erase_comments(s):return re.sub(r'/\*.*?\*/',lambda m:' '*len(m[0]),s,flags=re.S)
def closing(s,start):
 depth=0
 for i in range(start,len(s)):
  if s[i]=='{':depth+=1
  if s[i]=='}':
   depth-=1
   if depth==0:return i
 raise ValueError('unbalanced C braces')
def build(src,vlen=128,do_while_normalise=False,vl_context=False):
 s=(src/'unit.c').read_text();original=tokens(s);pos=s.index('void test_rvv(');h,b=s[:pos],s[pos:];old=re.search(r'/\*@ With .*?\*/',b,re.S)[0];contract=re.search(r'/\*@ With .*?\*/',(PKG/'proof/templates/gemm-neon.c').read_text(),re.S)[0];contract=contract.replace('vsl_ok(8,vf2)',f'vsl_ok({vlen//16},vf2)').replace('vsl_ok(16,vf4)',f'vsl_ok({vlen//8},vf4)');contract=contract.replace('probe_geometry(', 'problem_nan_free(MR0,N0,KC0/4,A,W,lo,hi) && probe_geometry(');b=b.replace(old,contract,1)
 # The internal resource contract reuses the NEON snapshot, with explicit C-017b.
 # Its public refinement therefore reuses the same checked entry arithmetic.
 substitutions={'((uintptr_t)(w@pre))':'BW0','((uintptr_t)(a@pre))':'BA0','mr@pre':'MR0','nc@pre':'N0','kc@pre':'KC0','a_stride@pre':'SA0','cm_stride@pre':'SC0'}
 def replace_ann(m):
  t=m[0]
  for x,y in substitutions.items():t=t.replace(x,y)
  return t
 b=re.sub(r'/\*@.*?\*/',replace_ann,b,flags=re.S)
 imports='''
/*@ Import Coq Require Import C03Gemm.ProbeGeometry C03Gemm.OutputFinish C03Gemm.Progress RvvVector RvvOriginalVector C03Conditions.Conditions */
/*@ Extern Coq
 (Z::min : Z -> Z -> Z)
 (problem_nan_free : Z -> Z -> Z -> list (list fp32) -> list fp32 -> fp32 -> fp32 -> Prop)
 (row_alias : Z -> Z -> Z)
 (probe_geometry : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (advance : (Z -> Z) -> Z -> Z -> (Z -> Z))
 (out_frame : Z -> Z -> Z -> Z -> Z -> list (list fp32) -> list fp32 -> fp32 -> fp32 -> (Z -> Z) -> Z -> Z -> Z -> Assertion)
 (rvv_acc_vec : Z -> Z -> Z -> Z -> Z -> list fp32 -> list fp32 -> list Z -> Prop)
 (rvv_result_vec : Z -> Z -> Z -> Z -> list fp32 -> list fp32 -> list Z -> fp32 -> fp32 -> Prop) */
'''
 K='(KC0/4)';P='(N0-nc)';pure=contract.split(' Require ',1)[1].split(' && input_rows',1)[0];common=' && '.join(x.strip()for x in pure.split('&&')if x.strip()not in ['nc==N0','w==BW0'])
 ro=f'input_rows(MR0,BA0,SA0,{K},A) * packed_heap(BW0,N0,{K},W,M) * store(&(((struct xnn_f32_minmax_params*)BP0)->scalar.min),float,lo) * store(&(((struct xnn_f32_minmax_params*)BP0)->scalar.max),float,hi)'
 out=lambda phi:f'out_state(MR0,BC0,SC0,N0,{K},A,W,lo,hi,{phi})'
 clean=erase_comments(b);edits=[];loop_count=0;store_count=0;merge_count=0;branches=list(re.finditer(r'case\s+([1234])\s*:\s*\{',clean));assert len(branches)==4
 for branch in branches:
  nr=int(branch[1])if branch[1]else 1;start=clean.index('{',branch.start());end=closing(clean,start);section=clean[start:end];tail=re.search(r'while\s*\(1\)\s*\{'if do_while_normalise else r'\bdo\s*\{',section);assert tail;tailpos=start+tail.start();tailopen=start+section.index('{',tail.start());tailclose=closing(clean,tailopen)
  rowptr=' && '.join(f'a{r}==BA0+{r}*SA0'for r in range(nr));cptr=' && '.join(f'c{r}==BC0+{r}*SC0+4*{P}'for r in range(nr));basics=common+f' && MR0=={nr} && min_v==lo && max_v==hi && bits32(min_v)==bits32(lo) && bits32(max_v)==bits32(hi) && kc_elements=={K} && tile_stride==8+8*{K} && '+rowptr
  main=basics+f' && 0<=nc && nc<=N0 && {P}%16==0 && w==BW0+32*({K}+1)*({P}/8) && '+cptr+' && '+ro+' * '+out(f'uniform({P})')
  # Zero-product guards preserve the disjunctions without splitting QCP loop states.
  outer=basics+f' && 0<=nc && nc<16 && nc<=N0 && nc*({P}%8)==0 && w==BW0+32*({K}+1)*(({P}+7)/8) && '+' && '.join(f'nc*(c{r}-(BC0+{r}*SC0+4*{P}))==0'for r in range(nr))+' && '+ro+' * '+out(f'uniform({P})')
  if do_while_normalise:edits.append((tailpos,tailpos,'/*@ Inv '+outer.replace('0<=nc','0<nc',1)+' */\n'))
  else:edits.append((tailclose+1,tailclose+1,'\n/*@ Inv '+outer+' */\n'))
  loop_count+=1
  for lm in re.finditer(r'while\s*\(\((nc\s*>=\s*16|k\s*>=\s*4\s*\*\s*sizeof\(float\)|k\s*>\s*0)\)\)\s*\{',section):
   at=start+lm.start();condition=lm[1]
   if condition.startswith('nc'):inv=main
   else:
    mainpath=at<tailpos;cap=vlen//16 if mainpath else vlen//8;names=[(r,z,f'vacc{r}{z}'if mainpath else f'vacc{r}')for r in range(nr)for z in (range(2)if mainpath else range(1))];exists=' '.join(f'(V{r}_{z}:list Z)'for r,z,v in names);arrays=' * '.join(f'UIntArray::full({v}.s,{cap},V{r}_{z})'for r,z,v in names);acc=' && '.join(f'rvv_acc_vec(vl,N0,{K},((KC0-k)/4),({P}+{8*z}),Znth({r},A,nil),W,V{r}_{z})'for r,z,v in names);ptrs=' && '.join(f'ak{r}==BA0+{r}*SA0+KC0-k'for r in range(nr))
    if mainpath:
     weight='w==BW0+32*('+K+f'+1)*({P}/8) && '+' && '.join(f'w{z}==BW0+32*((({P}/8+{z})*({K}+1))+1+(KC0-k)/4)'for z in range(2));vl='vl==8 && 16<=nc && '+P+'%16==0'
    else:weight=f'w==BW0+32*(({P}/8)*({K}+1)+1+(KC0-k)/4)';vl=f'vl==Z::min(nc,8) && nc<16 && {P}%8==0'
    if vl_context:vl+=' && 0<=vl && vl<=8'
    inv='exists '+exists+', '+basics+f' && 0<nc && nc<=N0 && 0<=k && k<=KC0 && k%4==0 && '+vl+' && '+cptr+' && '+ptrs+' && '+weight+' && '+acc+' && '+ro+' * '+out(f'uniform({P})')+' * '+arrays
   edits.append((at,at,'/*@ Inv '+inv+' */\n'));loop_count+=1
   if condition.startswith('k')and'>='in condition:
    body_start=clean.index('{',at)+1;cut=inv.replace(', ', ', k>=16 && ',1)
    edits.append((body_start,body_start,'\n/*@ Assert '+cut+' */\n'));merge_count+=1
  phi=f'uniform({P})';tail_phi=f'uniform({P})'
  stores=list(re.finditer(r'qcp_p_vse32_v_f32m([24])\(([^;]+),\s*&vacc([0-3])([01]?),\s*vl\);',section));assert len(stores)==3*nr,(nr,len(stores))
  for sm in stores:
   at=start+sm.start();finish=start+sm.end();mainpath=sm[1]=='2';r=int(sm[3]);z=int(sm[4]or'0');cap=vlen//16 if mainpath else vlen//8;reg='vacc'+sm[3]+sm[4];off=f'({P}+{8*z})';state=phi if mainpath else tail_phi;nextstate=f'advance({state},{r},{off}+vl)';addr=f'(BC0+{r}*SC0+4*{off})';arr=f'UIntArray::full({reg}.s,{cap},V)';good=f'rvv_result_vec(vl,N0,{K},{off},Znth({r},A,nil),W,V,lo,hi)';bounds=f'MR0=={nr} && 0<=vl && vl<=8 && 0<={off} && {off}+vl<=N0';frame=f'out_frame(MR0,BC0,SC0,N0,{K},A,W,lo,hi,{state},{r},{off},vl)'
   # Match the actual store address first; leave canonical-address equality as a VC.
   # A difference avoids eager substitution, including integer-cast address terms.
   if vl_context and mainpath:bounds+=' && vl-8==0'
   retained=('0<=vl && vl<=8 && '+('vl-8==0 && 'if mainpath else''))if vl_context else''
   before=f'/*@ exists (V:list Z), {bounds} && {good} && {arr} * {out(state)} which implies exists (V:list Z), {bounds} && {good} && {arr} * FloatArray::undef_full({addr},vl) * {frame} */\n';after=f'\n/*@ exists (V:list Z) (D:Z), D-{addr}==0 && {bounds} && {good} && {arr} * FloatArray::full(D,vl,rv_vse_f32_list(vl,V)) * {frame} which implies {retained}{out(nextstate)} * (exists (V:list Z), {good} && {arr}) */'
   if mainpath:phi=nextstate
   else:tail_phi=nextstate
   last=(mainpath and r==nr-1 and z==1)or(not mainpath and r==nr-1)
   # Keep vl owned until its original C block leaves scope.
   if last:after+='\n/*@ MR0=='+str(nr)+(' && vl-8==0'if mainpath else(' && 0<=vl && vl<=8'if vl_context else''))+f' && {out(nextstate)} which implies '+('vl==8 && 'if mainpath else'')+f'{out("uniform("+P+("+16)"if mainpath else"+vl)"))} */'
   edits.append((at,finish,before+b[at:finish]+after));store_count+=1
 bodyopen=clean.index('{');bodyend=closing(clean,bodyopen);edits.append((bodyopen+1,bodyopen+1,f'\n/*@ 1<=MR0 && MR0<=4 && 0<N0 && output_rows(MR0,BC0,SC0,N0) which implies {out("uniform(0)")} */\n'));edits.append((bodyend,bodyend,f'\n/*@ 1<=MR0 && MR0<=4 && {out("uniform(N0)")} which implies output_done(MR0,BC0,SC0,N0,{K},A,W,lo,hi) */\n'))
 for a,z,t in sorted(edits,reverse=True):b=b[:a]+t+b[z:]
 s=h+imports+b;assert tokens(s)==original;assert loop_count==24 and store_count==30 and merge_count==8,(loop_count,store_count);return s,dict(C_tokens_unchanged=True,loop_invariants=loop_count,output_store_sites=store_count,depth_body_merge_asserts=merge_count,exact_clamp_bits_invariants=24,internal_contract_refines_A09_with_C017b=True,do_while_normalise=do_while_normalise,vl_context_repair=vl_context,vl_range_invariants=16 if vl_context else 0,vl_range_retained_store_closures=30 if vl_context else 0,main_store_exact_vl_contexts=20 if vl_context else 0,tail_progress_range_contexts=4 if vl_context else 0)
