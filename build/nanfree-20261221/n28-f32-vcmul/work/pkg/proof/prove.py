#!/usr/bin/env python3
"""Compile each selected body obligation; missing proofs remain explicit failures."""
import argparse,json,os,re,resource,subprocess,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--isa',choices=['neon','rvv','spec'],required=True);p.add_argument('--vlen',type=int,default=128);p.add_argument('--jobs',type=int,default=8);p.add_argument('--attempt',required=True);p.add_argument('--unit-suffix',default='');p.add_argument('--names',nargs='*');p.add_argument('--show',action='store_true');p.add_argument('--final',action='store_true');a=p.parse_args();assert a.jobs in (8,32)
PKG=Path(__file__).resolve().parents[1];root=a.repo.resolve();rd=a.run_dir.resolve();tag=a.isa+str(a.vlen);unit=rd/(tag+a.unit_suffix)
out=unit/'proofs'/a.attempt;out.mkdir(parents=True,exist_ok=False)
goal=(unit/'qcp/flat_goal.v').read_text();stub=(unit/'qcp/flat_proof_auto.v').read_text();pre=stub[:stub.index('Lemma ')]
names=re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M);assert names
if a.names:names=[n for n in names if n in a.names];assert names
flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];base=[]
for d,n in [('rvv','VektoRvv'),('neon','NeonLib'),('own','C28'),('strat','C28Strategies'),('nstrat','NeonStrategies')]:base+=['-Q',str(rd/d),n]
namespace='C28VC'+tag
base+=['-Q',str(unit/'qcp'),'C28'+tag,'-Q',str(out),namespace]
if a.isa=='rvv':base+=['-Q',str(unit/'layout'),'C28Layout'+str(a.vlen)]
def one(item):
 i,name=item;file=out/f'VC{i:03}.v';manual=PKG/'proof/manual'/(name+'.inc')
 if manual.exists():body=manual.read_text().replace('@N@',str(a.vlen//16))
 else:
  begin=f'unfold {name};'
  if '_entail_' in name or '_return_' in name:begin+='left;'
  if '_partial_solve_' in name and not name.endswith('_pure') and f'Definition {name}_aux' in goal:begin+=f'intro Hpure;unfold {name}_aux;'
  body='Proof. '+begin+'''pre_process;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size UndefStructPredfloat32x4_t UndefStructPredfloat32x2_t] in *;
 try unfold UndefStructPredvfloat32m2_t;csimpl;repeat rewrite local_field_address;entailer!;
 try pose proof (Z.quot_rem batch 4 ltac:(lia));
 try pose proof (Z.quot_rem batch_pre 4 ltac:(lia));
 try pose proof (Z.quot_rem batch_pre 2 ltac:(lia));
 try pose proof (Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia));
 try subst ai;try subst bi;try subst out_i;try replace(i+ -vl)with(i-vl)in * by lia;
 rewrite ?cm_addr_quot,?cm_addr_quot2,?cm_addr_rem,?cm_addr_rem2 in *;
 rewrite ?Z.sub_diag in *;rewrite ?Z.rem_0_l,?Z.quot_0_l in *;
 try rewrite cm_piece_length in * by lia;
 repeat match goal with Hcmp:comparison_result ?n ?L (cm_piece ?m 0 ?n ?n ?X ?Y) ?r |- _ =>
 match goal with Hf:fp_eqv L (cm_piece m 0 n n X Y) |- _ =>
 let Hr:=fresh "Hresult" in assert(Hr:r=1)by
 (exact (cm_cmp_one m n X Y L r ltac:(lia) Hf Hcmp));clear Hcmp;try subst r end end;
 try solve [match goal with Hf:fp_eqv ?L ?B |- Zlength ?L = _ =>
 eapply fp_eqv_zlength;[exact Hf|rewrite ?cm_piece_length by lia;lia] end];
 try lia;try solve [apply Z.quot_pos;lia];
 try solve [apply FloatArray.undef_full_split_to_undef_full;lia];
 try solve [unfold UndefStructPredvfloat32m2_t;csimpl;entailer!];
 try solve [unfold UndefStructPredvfloat32m2_t;repeat rewrite local_field_address;apply derivable1_refl];
 try solve [unfold UndefStructPredfloat32x4_t;rewrite local_field_address;apply derivable1_refl];
 try solve [unfold UndefStructPredfloat32x2_t;rewrite local_field_address;apply derivable1_refl];
 try solve [apply UIntArray.full_to_undef_full];
 try solve [try unfold UndefStructPredfloat32x4_t;try unfold UndefStructPredfloat32x2_t;repeat rewrite local_field_address;
 match goal with |- context[FloatArray.full ?p ?n ?X] => sep_apply(FloatArray.full_to_mixed_full p n X) end;entailer!];
 try solve [destruct(aligned_tail_cases batch ltac:(lia) ltac:(assumption))as[E|[E|[E|E]]];subst batch;cbn in *;lia]. Qed.
'''
 if not manual.exists() and name.endswith('_pure'):
  tactic=body[body.index('pre_process;'):body.rindex(' Qed.')].rstrip().rstrip('.')
  body='Proof. unfold '+name+'. first [solve [left; '+tactic+'] | solve [right; '+tactic+'] | solve ['+tactic+']]. Qed.\n'
 assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|timeout)\b',body)
 if a.show:
  if name.endswith('_pure') and not manual.exists():body='Proof. unfold '+name+'. try left;'+tactic+'. Qed.'
  body=body.replace('Qed.','Show. Abort.')
 file.write_text(pre+'From C28 Require Import Address Memory Neon Blocks Observation SpecMemory.\n'+f'Lemma proof_of_{name} : {name}.\n'+body)
 cmd=['timeout','900'if a.final else '120','prlimit','--as=34359738368','--',str(root/'.local/qcp/env-exec.sh'),*flags,*base,str(file)]
 t=time.monotonic();z=subprocess.run(cmd,cwd=rd,capture_output=True,text=True);(out/f'VC{i:03}.log').write_text(z.stdout+z.stderr)
 print(name,z.returncode,flush=True)
 return dict(name=name,file=file.name,argv=cmd,rc=z.returncode,seconds=time.monotonic()-t)
t=time.monotonic()
with ThreadPoolExecutor(max_workers=a.jobs)as pool:rows=list(pool.map(one,enumerate(names)))
status=dict(partial=True,diagnostic_only=a.show,whole_kernel_verified=False,argv=list(map(str,__import__('sys').argv)),jobs=a.jobs,commands=rows,seconds=time.monotonic()-t,passed=sum(r['rc']==0 for r in rows),total=len(rows),children_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
status['rc']=3
if a.final:
 try:
  assert not a.show and not a.names and status['passed']==len(names)
  declarations=[]
  for i,n in enumerate(names):declarations.append(f'Definition proof_of_{n} := {namespace}.VC{i:03}.proof_of_{n}.')
  text='Require C28Strategies.c28_array_strategy_proof.\n'
  if a.isa=='neon':text+='Require NeonStrategies.neon_array_strategy_proof.\n'
  if a.isa=='spec':text+='Require C28Strategies.c28_compare_array_strategy_proof.\n'
  text+=f'From C28{tag} Require Import flat_goal.\n'
  text+='\n'.join(f'Require {namespace}.VC{i:03}.'for i in range(len(names)))+'\n'
  text+='Module Checked : VC_Correct.\nInclude C28Strategies.c28_array_strategy_proof.\n'
  if a.isa=='neon':text+='Include NeonStrategies.neon_array_strategy_proof.\n'
  if a.isa=='spec':text+='Include C28Strategies.c28_compare_array_strategy_proof.\n'
  text+='\n'.join(declarations)+'\nEnd Checked.\n'
  (out/'Final.v').write_text(text)
  def final_compile(name):
   cmd=['timeout','900','prlimit','--as=34359738368','--',str(root/'.local/qcp/env-exec.sh'),*flags,*base,str(out/(name+'.v'))]
   t=time.monotonic();z=subprocess.run(cmd,cwd=rd,capture_output=True,text=True);(out/(name+'.log')).write_text(z.stdout+z.stderr)
   status['commands'].append(dict(name=name,argv=cmd,rc=z.returncode,seconds=time.monotonic()-t))
   assert z.returncode==0,name
   return z.stdout+z.stderr
  final_compile('Final')
  constants=[namespace+'.Final.Checked.proof_of_'+n for n in names]
  for folder,stem,prefix in [('strat','c28_array','C28Strategies')]+([('nstrat','neon_array','NeonStrategies')]if a.isa=='neon'else[])+([('strat','c28_compare_array','C28Strategies')]if a.isa=='spec'else[]):
   fields=re.findall(r'^\s*Axiom (\w+_correctness)\s*:',(rd/folder/(stem+'_strategy_goal.v')).read_text(),re.M)
   constants += [prefix+'.'+stem+'_strategy_proof.'+f for f in fields]
  imports=f'Require {namespace}.Final.\n'
  (out/'Assumptions.v').write_text(imports+'\n'.join('Print Assumptions '+c+'.' for c in constants)+'\n')
  text=final_compile('Assumptions')
  allowed={x.split('#')[0].strip()for x in(root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines()if x.split('#')[0].strip()}
  used=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',text,re.M))-{'Axioms'}
  assert not used-allowed,sorted(used-allowed)
  assert text.count('Axioms:')+text.count('Closed under the global context')==len(constants)
  status.update(rc=0,partial=False,scope="single-C-unit",all_body_obligations_checked=True,assumption_blocks=len(constants),assumptions=sorted(used))
 except Exception as e:status.update(rc=1,error=repr(e))
status['seconds']=time.monotonic()-t
(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps({k:status[k]for k in ['passed','total','seconds']}));print('failed:',[r['name']for r in rows if r['rc']])
raise SystemExit(status['rc'])
