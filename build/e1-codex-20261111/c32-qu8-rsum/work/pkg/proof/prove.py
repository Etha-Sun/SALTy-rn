"""Check every obligation of one freshly generated C unit, including its VC_Correct module."""
import argparse,concurrent.futures,hashlib,json,os,re,resource,subprocess,sys,time
from pathlib import Path
sys.dont_write_bytecode=True
from paths import PKG,REPO
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--unit-dir',required=True);p.add_argument('--label',required=True);p.add_argument('--coq-root',required=True);p.add_argument('--library-coq-root');p.add_argument('--run-dir',required=True);p.add_argument('--timeout',type=int,default=300);p.add_argument('--only');a=p.parse_args()
assert a.jobs in [8,32]
u=Path(a.unit_dir).resolve();c=Path(a.coq_root).resolve();lc=Path(a.library_coq_root).resolve() if a.library_coq_root else c
r=Path(a.run_dir).resolve();r.mkdir(parents=True,exist_ok=False)
s=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,scope='one C body plus its strategy fields',rc=3,partial=True,whole_kernel_verified=False,commands=[])
t0=time.monotonic();flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
stub=(u/'proof/unit_proof_auto.v').read_text();namespace=re.search(r'From (\w+) Require Import unit_goal\.',stub)[1];proofns='VC'+namespace
base=['-Q',str(lc/'NeonLib'),'NeonLib','-Q',str(lc/'VektoRvv'),'VektoRvv','-Q',str(c/'C32'),'C32','-Q',str(lc/'Strategies'),'C32Strategies','-Q',str(u/'proof'),namespace,'-Q',str(r),proofns]
if a.label.startswith('rvv'):base+=['-Q',str(u/'layout'),'C32Layout'+a.label[3:]]
def save():s['seconds']=time.monotonic()-t0;(r/'status.json').write_text(json.dumps(s,indent=2)+'\n')
def run(label,path):
 cmd=['timeout',str(a.timeout),'prlimit','--as=34359738368','--',str(REPO/'.local/qcp/env-exec.sh'),*flags,*base,str(path)]
 t=time.monotonic()
 with (r/(label+'.log')).open('w') as f:q=subprocess.run(cmd,cwd=r,stdout=f,stderr=subprocess.STDOUT)
 return dict(label=label,argv=cmd,rc=q.returncode,seconds=time.monotonic()-t,timeout_seconds=a.timeout,memory_bytes=32*1024**3,resource_children_snapshot=list(resource.getrusage(resource.RUSAGE_CHILDREN)))
def sequential(label,path):
 row=run(label,path);s['commands'].append(row);save()
 if row['rc']:raise RuntimeError(label+': rc='+str(row['rc']))
try:
 text=(u/'proof/unit_goal.v').read_text();original=text
 for part in ['goal','proof']:text=text.replace('Require Import c32_strategy_'+part+'.','Require Import C32Strategies.c32_strategy_'+part+'.')
 (u/'proof/unit_goal.v').write_text(text)
 s['goal_sha256']=hashlib.sha256(text.encode()).hexdigest();s['qualification_only']=text==original or original.replace('Require Import c32_strategy_goal.','Require Import C32Strategies.c32_strategy_goal.').replace('Require Import c32_strategy_proof.','Require Import C32Strategies.c32_strategy_proof.')==text
 assert s['qualification_only']
 if a.label.startswith('rvv'):sequential('Layout',u/'layout/Layout.v')
 sequential('Goal',u/'proof/unit_goal.v')
 names=re.findall(r'^Axiom proof_of_(\w+)\s*:',text,re.M);assert names and len(names)==len(set(names))
 preamble=stub[:stub.index('Lemma ')]+'\nImport ListNotations.\n'+('\nFrom C32 Require Import NeonSum RvvSum RvvAutomation.\n' if a.label.startswith('rvv') else '\nFrom C32 Require Import NeonSum.\n' if a.label=='neon' else '\nFrom C32 Require Import Reduction.\n')
 setup='''pre_process; try unfold UndefStructPreduint8x16_t, UndefStructPreduint16x8_t, UndefStructPreduint32x4_t; ''' if a.label=='neon' else '''pre_process; try unfold UndefStructPredvuint8m2_t, UndefStructPredvuint16m4_t, UndefStructPredvuint32m1_t; ''' if a.label.startswith('rvv') else 'pre_process; '
 setup+='''cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *; csimpl; entailer!; try lia; try apply UCharArray.full_to_undef_full; try apply UShortArray.full_to_undef_full; try apply UIntArray.full_to_undef_full'''
 def one(item):
  i,n=item;path=r/f'VC{i:03}.v';head=f'unfold {n}; '
  if f'Definition {n}_aux' in text:head+=f'intro Hpure; unfold {n}_aux; '
  body='Proof. '+head+setup+'. Qed.\n'
  family='neon' if a.label=='neon' else 'rvv' if a.label.startswith('rvv') else 'spec'
  manual=PKG/'proof/manual'/family/(n+'.v.inc')
  if manual.exists():body=manual.read_text().replace('@N@',str(int(a.label[3:])//4) if family=='rvv' else '').replace('@M@',str(int(a.label[3:])//32) if family=='rvv' else '')
  if family=='rvv':body=re.sub(r'@(\d+)N@',lambda m:str(int(m[1])*(int(a.label[3:])//4)),body)
  assert not re.search(r'\b(?:Admitted|admit|Axiom)\b',body)
  assert not re.search(r'\btimeout\s+\d',body)
  path.write_text(preamble+f'Lemma proof_of_{n} : {n}.\n'+body)
  return dict(name=n,module=path.stem,**run(path.stem,path))
 selected=list(enumerate(names))
 if a.only:
  chosen=set(a.only.split(','));assert chosen<=set(names),chosen-set(names);selected=[x for x in selected if x[1] in chosen]
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:rows=list(pool.map(one,selected))
 s['commands']+=rows;s.update(total=len(rows),proved=sum(x['rc']==0 for x in rows));save()
 if s['proved']!=s['total']:raise RuntimeError(f"body obligations {s['proved']}/{s['total']}")
 if a.only:raise RuntimeError('Selected obligations only; full VC_Correct not checked')
 checked=r/'Checked.v';checked.write_text(f'From {namespace} Require Import unit_goal.\nFrom C32Strategies Require Import c32_strategy_proof.\nFrom {proofns} Require Import '+ ' '.join(x['module'] for x in rows)+'.\nModule Checked : VC_Correct.\nInclude c32_strategy_proof.\n'+''.join('Include '+x['module']+'.\n' for x in rows)+'End Checked.\n')
 sequential('Checked',checked)
 audit=r/'Assumptions.v';audit.write_text('Require '+proofns+'.Checked.\n'+''.join(f'Print Assumptions {proofns}.Checked.Checked.proof_of_{n}.\n' for n in names)+''.join(f'Print Assumptions C32Strategies.c32_strategy_proof.c32_strategy{i}_correctness.\n' for i in [1,2,3,4]))
 sequential('Assumptions',audit)
 allowed={x.split('#')[0].strip() for x in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()}
 log=(r/'Assumptions.log').read_text();assumptions=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
 assert assumptions<=allowed,sorted(assumptions-allowed)
 assert 'addr_of_arrow_field_inv' not in log
 s.update(rc=0,partial=False,unit_verified=True,assumptions=sorted(assumptions),unknown_assumptions=[])
except Exception as e:s.update(rc=3,partial=True,error=str(e))
finally:save()
print(json.dumps({k:v for k,v in s.items() if k in ['rc','partial','total','proved','error','unit_verified']}));sys.exit(s['rc'])
