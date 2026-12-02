#!/usr/bin/env python3
"""Comment-only contract/invariant insertion into rule-tool output.
No C statement changes are permitted. Contracts of the public declarations and
actual units come from one generated table (future equality gate also checks tokens).
"""
import pathlib,re,json
P=pathlib.Path(__file__).resolve().parents[1];R=P.parents[4];LIB=R/'build/e2e3-workers-20261106/intrinsics-v1.1'
args=['channels','output_width','input','weights','output','input_stride','output_increment','input_offset','input_pixel_stride','zero']
getters=['dw_channels','dw_width','dw_input','dw_weights','dw_out','dw_input_stride','dw_out_increment','dw_offset','dw_pixel_stride','dw_zero_ptr']
bind=[a+'=='+b+'(D)' for a,b in zip(args,getters)]
base=['params!=0','channels>0','output_width>0',*bind,'dw_valid(F,P,W,D)','dw_distinct(W)','dw_present(F,&(params->scalar.min))','dw_present(F,&(params->scalar.max))','dw_same(lo,dw_get(F,&(params->scalar.min)))','dw_same(hi,dw_get(F,&(params->scalar.max)))']
heap='dw_data(F) * dw_ptr_data(P) * dw_output(W,O)'
contracts={}
for isa,N in [('neon',None),('rvv128',16),('rvv256',32),('rvv512',64)]:
 rvv=isa.startswith('rvv');fn='test_rvv' if rvv else 'test_neon'
 path=P/('proof/lowered/rvv/f32-dwconv-minmax.Bopt-rvv.lowered.c' if rvv else 'proof/lowered/neon/neon.normalized.c')
 source=path.read_text();source=source[source.index('void '+fn+'('):]
 brace=source.index('{');signature=source[:brace]
 req=base+(['vsl_ok('+str(N)+',vf)'] if rvv else [])
 ghosts='(D:Geometry) (F:DwROMap) (P:DwPtrMap) (W:list Z) (O:DwOutput) (lo:fp32) (hi:fp32)'+(' (vf:Z->Z)' if rvv else '')
 result=('dw_B_result(vf,F,P,D,lo,hi,O)' if rvv else 'dw_A_result(F,P,D,lo,hi,O)')
 contract='/*@ With '+ghosts+'\n Require '+' && '.join(req)+' && '+heap+'\n Ensure exists O2, dw_result_related(W,D,O,'+result+',O2) && dw_data(F) * dw_ptr_data(P) * dw_output(W,O2) */'
 contracts[isa]=signature+contract+';\n'
 # Macro/type handling is done by preprocessing. The kernel statements stay intact.
 libhdr=LIB/('rvv/rvv_contracts_vlen'+str(N*8)+'.h' if rvv else 'neon/neon_contracts.h')
 # VLEN = 8*VLMAX for e32m4.
 prefix='#include "'+str(libhdr)+'"\n#include "'+str(P/'contracts/model/memory.h')+'"\n'
 prefix+='typedef unsigned long long uintptr_t; typedef long long intptr_t;\n'
 prefix+='struct xnn_f32_minmax_params { struct {float min;float max;} scalar; };\n'
 prefix+='void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;\n'
 if rvv:
  # Includes/macros are outside the selected function. Reintroduce only spelling macros.
  prefix+='#define assert(c) qcp_assert(c)\n#define XNN_OOB_READS\n#define XNN_UNPREDICTABLE(x) (x)\n'
 ns='DwconvNeon' if isa=='neon' else 'DwconvRvv'+isa[3:]
 prefix+='/*@ Import Coq Require Import '+ns+'.Registers */\n'
 prefix+='/* [VEKTO-C-018] Read-only memory and output are separated in Require; no in-place calls. */\n'
 annotated=signature+contract+'\n'+source[brace:]
 if rvv:
  annotated=annotated.replace('__riscv_vsetvl_e32m4(c_rem);','__riscv_vsetvl_e32m4(c_rem) /*@ where vf=vf */;')
 if not rvv:
  # Full live-variable loop assertions; no C statements are changed.
  consts='UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo))'
  pp='(dw_width(D)-output_width)'; cc='(channels-c)'
  static=['channels==dw_channels(D)','weights==dw_weights(D)','input_stride==dw_input_stride(D)','output_increment==dw_out_increment(D)','input_pixel_stride==dw_pixel_stride(D)','zero==dw_zero_ptr(D)','params==params@pre','params!=0','channels>0','dw_width(D)>0','dw_valid(F,P,W,D)','dw_distinct(W)','dw_present(F,&(params->scalar.min))','dw_present(F,&(params->scalar.max))','dw_same(lo,dw_get(F,&(params->scalar.min)))','dw_same(hi,dw_get(F,&(params->scalar.max)))']
  def state(pures,progress,tag='Assert'):
   return '/*@ '+tag+' exists ST, '+' && '.join(pures)+' && dw_result_related(W,D,O,'+progress+',ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * '+consts+' */'
  def outer(body=False):
   q=static+['0<=output_width','output_width<=dw_width(D)','input==dw_table(D,'+pp+')','input_offset==dw_offset_at(D,'+pp+')','output==dw_output_at(D,'+pp+')']
   if body:q+=['0<output_width']+['dw_ptr_present(P,pointer_offset(input,'+str(t)+',float*))' for t in range(3)]+['dw_ptr_get(P,pointer_offset(input,'+str(t)+',float*))!=0' for t in range(3)]
   return state(q,'dw_A_progress(F,P,D,'+pp+',0,lo,hi,O)','Assert' if body else 'Inv Assert')
  def inner(body=False,tail=False):
   q=static+['0<output_width','output_width<=dw_width(D)','input==dw_table(D,'+pp+'+1)','input_offset==dw_offset_at(D,'+pp+')','0<=c','c<=channels',cc+'%4==0','output==dw_output_at(D,'+pp+')+4*'+cc,'w==pointer_offset(weights,4*'+cc+',float)']
   q+=['i'+str(t)+'==dw_input_row(P,D,'+pp+','+str(t)+')+4*'+cc for t in range(3)]
   progress='dw_A_progress(F,P,D,'+pp+','+cc+',lo,hi,O)'
   windows=['dw_window(F,w,4)']+['dw_window(F,i'+str(t)+',4)' for t in range(3)]+['dw_window(F,pointer_offset(w,'+str(t*4)+',float),4)' for t in range(4)]
   if body:q+=['c>=4','dw_write_window(W,output,4)']+windows
   if tail:
    branches=[]
    for remaining in [1,2,3]:
     qq=q+windows+['c=='+str(remaining),'dw_write_window(W,output,1)']
     if remaining>=2:qq+=['dw_write_window(W,output,2)']
     if remaining==3:qq+=['dw_write_window(W,pointer_offset(output,2,float),1)']
     branches.append('('+' && '.join(qq)+' && dw_result_related(W,D,O,'+progress+',ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * '+consts+')')
    return '/*@ Assert exists ST, '+' || '.join(branches)+' */'
   return state(q,progress,'Assert' if body else 'Inv Assert')
  annotated=annotated.replace('  do {','  do {\n'+outer(True),1)
  annotated=annotated.replace('    for (; c >= 4; c -= 4) {',inner(False)+'\n    for (; c >= 4; c -= 4) {\n'+inner(True),1)
  annotated=annotated.replace('    if (c != 0) {','    if (c != 0) {\n'+inner(tail=True),1)
  annotated=annotated.replace('  } while (output_width != 0);','  } '+outer(False)+' while (output_width != 0);',1)
  annotated=re.sub(r'qcpo_vst1q_f32\(([^;]+)\);',r'qcpo_vst1q_f32(\1) /*@ where m=4 */;',annotated)
  annotated=re.sub(r'qcpo_vst1_f32\(([^;]+)\);',r'qcpo_vst1_f32(\1) /*@ where m=2 */;',annotated)
  annotated=re.sub(r'qcpo_vst1_lane_f32\(([^;]+)\);',r'qcpo_vst1_lane_f32(\1) /*@ where m=1 */;',annotated)
  # Explicit array-view ghosts avoid guessing the window size from a map.
  annotated=re.sub(r'qcpo_vld1q_f32\(([^;]+), ([A-Za-z0-9_]+)\);',lambda m:'qcpo_vld1q_f32('+m.group(1)+', '+m.group(2)+') /*@ where base='+m.group(2)+', n=4, idx=0, L=dw_span(F,'+m.group(2)+',4) */;',annotated)
 if rvv:
  static=['channels==dw_channels(D)','output_width==dw_width(D)','input==dw_input(D)','weights==dw_weights(D)','output==dw_out(D)','input_stride==dw_input_stride(D)','output_increment==dw_out_increment(D)','input_offset==dw_offset(D)','input_pixel_stride==dw_pixel_stride(D)','zero==dw_zero_ptr(D)','params==params@pre','params!=0','channels>0','output_width>0','dw_valid(F,P,W,D)','dw_distinct(W)','dw_same(lo,dw_get(F,&(params->scalar.min)))','dw_same(hi,dw_get(F,&(params->scalar.max)))','dw_present(F,&(params->scalar.min))','dw_present(F,&(params->scalar.max))','dw_same(v_min,lo)','dw_same(v_max,hi)','vsl_ok('+str(N)+',vf)','0<=c_rem','c_rem<=channels','channel_idx==channels-c_rem','dw_B_cursor(vf,channels,channel_idx)']
  static+=['dw_ptr_present(P,pointer_offset(input,'+str(t)+',float*))' for t in range(3)]+['dw_ptr_get(P,pointer_offset(input,'+str(t)+',float*))!=0' for t in range(3)]
  regnames=['vb','vk0','vk1','vk2','vi0','vi1','vi2']
  def rstate(phase,tag='Assert',extra=None):
   q=list(static);slots=[];ghosts=['ST']
   if phase=='outer':
    q+=['w==pointer_offset(weights,4*channel_idx,float)']
    progress='dw_B_progress(vf,F,P,D,channel_idx,lo,hi,O)'
   else:
    q+=['c_rem>0','vl==vsl_app(vf,c_rem)','1<=vl','vl<=c_rem','vl<='+str(N)]
    if phase=='vl':
     q+=['w==pointer_offset(weights,4*channel_idx,float)','dw_window(F,w,vl)','dw_window(F,pointer_offset(w,vl,float),vl)','dw_window(F,pointer_offset(w,vl+vl,float),vl)','dw_window(F,pointer_offset(w,(vl+vl)+vl,float),vl)']+['dw_window(F,pointer_offset(w,'+str(t)+'*vl,float),vl)' for t in range(1,4)]
     progress='dw_B_progress(vf,F,P,D,channel_idx,lo,hi,O)'
    else:
     q+=['w==pointer_offset(weights,4*channel_idx+4*vl,float)','output_step==word64(channels*sizeof(float)+output_increment)','i0==dw_input_row(P,D,0,0)','i1==dw_input_row(P,D,0,1)','i2==dw_input_row(P,D,0,2)']
     pixel='0' if phase=='preload' else 'ow'
     q+=['current_input==dw_table(D,'+pixel+')','current_input_offset==dw_offset_at(D,'+pixel+')','current_output==dw_output_at(D,'+pixel+')+4*channel_idx','dw_write_window(W,(float*)current_output,vl)']
     if phase=='preload':
      q+=['dw_window(F,i'+str(t)+'+channel_idx,vl)' for t in range(3)]
      progress='dw_B_progress(vf,F,P,D,channel_idx,lo,hi,O)'
     else:
      q+=['0<=ow','ow<=output_width-1']
      if phase=='inner':q+=['output_width>1']
      if phase=='drain':q+=['ow==output_width-1']
      progress='dw_B_inner_progress(vf,F,P,D,channel_idx,vl,ow,lo,hi,O)'
     count=4 if phase=='preload' else 7
     for j,name in enumerate(regnames[:count]):
      tail='T'+str(j);ghosts.append(tail);q+=['Zlength('+tail+')=='+str(N)+'-vl']
      ptr='pointer_offset(weights,4*channel_idx+'+str(j)+'*vl,float)' if j<4 else 'pointer_offset(dw_input_row(P,D,ow,'+str(j-4)+'),channel_idx,float)'
      slots.append('UIntArray::full('+name+'.s,'+str(N)+',app(dw_vload(F,'+ptr+',vl),'+tail+'))')
   if extra:q+=extra
   hh='dw_data(F) * dw_ptr_data(P) * dw_output(W,ST)'+(' * '+' * '.join(slots) if slots else '')
   return '/*@ '+tag+' exists '+ ' '.join(ghosts)+', '+' && '.join(q)+' && dw_result_related(W,D,O,'+progress+',ST) && '+hh+' */'
  annotated=annotated.replace('  while (c_rem > 0) {',rstate('outer','Inv Assert')+'\n  while (c_rem > 0) {',1)
  anchor='__riscv_vsetvl_e32m4(c_rem) /*@ where vf=vf */;'
  annotated=annotated.replace(anchor,anchor+'\n'+rstate('vl'),1)
  annotated=annotated.replace('    vfloat32m4_t vi0;',rstate('preload')+'\n    vfloat32m4_t vi0;',1)
  annotated=annotated.replace('      for (; ow < output_width - 1; ow++) {',rstate('inner','Inv Assert')+'\n      for (; ow < output_width - 1; ow++) {',1)
  anchor='        size_t next_input_offset = current_input_offset + input_pixel_stride;'
  nextfacts=['ow<output_width-1','next_input==dw_table(D,ow+1)','next_input_offset==dw_offset_at(D,ow+1)']+['dw_ptr_present(P,pointer_offset(next_input,'+str(t)+',float*))' for t in range(3)]+['dw_ptr_get(P,pointer_offset(next_input,'+str(t)+',float*))!=0' for t in range(3)]
  annotated=annotated.replace(anchor,anchor+'\n'+rstate('inner',extra=nextfacts),1)
  nextfacts+=['ni'+str(t)+'==dw_input_row(P,D,ow+1,'+str(t)+')' for t in range(3)]+['dw_window(F,ni'+str(t)+'+channel_idx,vl)' for t in range(3)]
  annotated=annotated.replace('        vfloat32m4_t vacc;',rstate('inner',extra=nextfacts)+'\n        vfloat32m4_t vacc;',1)
  anchor='    // Drain the pipeline: Process the final pixel segment.'
  annotated=annotated.replace(anchor,anchor+'\n'+rstate('drain'),1)
  # The v1.1 RVV load interface uses a byte base b, rather than NEON's base/idx.
  annotated=re.sub(r'qcp_p_vle32_v_f32m4\(([^;]+), ([^,;]+), vl\);',lambda m:'qcp_p_vle32_v_f32m4('+m.group(1)+', '+m.group(2)+', vl) /*@ where b='+m.group(2)+', n=vl, L=dw_span(F,'+m.group(2)+',vl) */;',annotated)
 unit=P/'proof/units'/isa/'kernel.c';unit.parent.mkdir(parents=True,exist_ok=True);unit.write_text(prefix+annotated)
(P/'contracts/model/kernel-contracts.json').write_text(json.dumps(contracts,indent=2)+'\n')
