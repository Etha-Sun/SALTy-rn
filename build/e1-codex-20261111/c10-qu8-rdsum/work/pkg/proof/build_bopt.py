import argparse,concurrent.futures,json,resource,shutil,subprocess,time,re,hashlib
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',required=True);p.add_argument('--goals',required=True);p.add_argument('--timeout',type=int,default=120);p.add_argument('--only');p.add_argument('--vlen',type=int,default=128,choices=[128,256,512]);a=p.parse_args();assert a.jobs==32
PKG=Path(__file__).resolve().parents[1];WORK=PKG.parent;REPO=__import__('paths').REPO;RUN=Path(a.run_dir).resolve();RUN.mkdir(parents=True,exist_ok=False)
CORE=RUN/'Core';RVV=RUN/'Rvv';LAY=RUN/'Layout';GOAL=RUN/'Goals';VCS=RUN/'VCs'
for d in (CORE,RVV,LAY,GOAL,VCS):d.mkdir()
for f in (PKG/'proof/coq/Core').glob('*.v'):shutil.copy2(f,CORE/f.name)
for name in ['BoptFacts','BoptVectorFacts','BoptPointerFacts','BoptOutputFacts']:shutil.copy2(PKG/f'proof/coq/{name}.v',VCS/f'{name}.v')
MANUAL=RUN/'Manual';shutil.copytree(PKG/'proof/manual',MANUAL)

shutil.copy2(REPO/'build/e2e3-workers-20261106/intrinsics-v1.6.4/rvv/RvvModel.v',RVV/'RvvModel.v');shutil.copy2(PKG/f'proof/coq/Layout{a.vlen}/Layout.v',LAY/'Layout.v')
generation=json.loads((Path(a.goals).parent/'status.json').read_text())
assert generation['rc']==0, 'Only a complete QCP generation can establish the interface'
assert generation['output_sha256'][Path(a.goals).name]==hashlib.sha256(Path(a.goals).read_bytes()).hexdigest(), 'generated goal drift'
s=Path(a.goals).read_text();(GOAL/'bopt_goal.v').write_text(s)
(RUN/'source-snapshot.json').write_text(json.dumps({str(f.relative_to(RUN)):hashlib.sha256(f.read_bytes()).hexdigest() for d in (CORE,RVV,LAY,GOAL,VCS,MANUAL) for f in d.iterdir() if f.is_file()},indent=2)+'\n')
# The goal imports no strategy proof when --no-strategy-gen is used; each VC proves the actual entailment,
# and StrategyCheck certificates are checked independently by build_strategy.py.
ENV=REPO/'.local/qcp/env-exec.sh';FLAGS=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(CORE),'Qu8Rdsum','-Q',str(RVV),'VektoRvv','-Q',str(LAY),f'Layout{a.vlen}','-Q',str(GOAL),f'Bopt{a.vlen}','-Q',str(VCS),'BoptVCs'];records=[]
def compile(file,timeout=600):
 cmd=[str(ENV),*FLAGS,str(file)];t=time.time()
 def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
 log_path=RUN/(file.stem+'.log')
 with log_path.open('w') as log:
  try:
   r=subprocess.run(cmd,cwd=RUN,stdout=log,stderr=subprocess.STDOUT,text=True,timeout=timeout,preexec_fn=limit);rc=r.returncode
  except subprocess.TimeoutExpired:
   rc=124;log.write('\nPROCESS TIMEOUT\n')
 row=dict(file=str(file.relative_to(RUN)),command=cmd,rc=rc,seconds=round(time.time()-t,3));return row
for group in ([CORE/'Model.v',RVV/'RvvModel.v',LAY/'Layout.v'],[CORE/'MemoryModel.v',CORE/'ControlModel.v',CORE/'VectorModel.v',CORE/'IntegerFacts.v'],[CORE/'ArrayWindow.v',CORE/'ProgramModel.v'],[CORE/'BoptModel.v',CORE/'RowFacts.v'],[GOAL/'bopt_goal.v']):
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:rs=list(ex.map(compile,group))
 records+=rs
 for r in rs:print(r['file'],r['rc'],flush=True)
 (RUN/'status.json').write_text(json.dumps(dict(jobs=a.jobs,whole_kernel_verified=False,kind='development VC replay',commands=records),indent=2)+'\n')
 if any(r['rc'] for r in rs):raise SystemExit(1)
for name in ['BoptFacts','BoptVectorFacts','BoptPointerFacts','BoptOutputFacts']:
 r=compile(VCS/(name+'.v'));records.append(r);print(r['file'],r['rc'],flush=True)
 (RUN/'status.json').write_text(json.dumps(dict(jobs=a.jobs,whole_kernel_verified=False,commands=records),indent=2)+'\n')
 if r['rc']:raise SystemExit(1)
fields=re.findall(r'^Axiom proof_of_(\w+)\s*:',s,re.M)
header='''From Coq Require Import ZArith Lia List String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qu8Rdsum Require Import BoptModel.
From VektoRvv Require Import RvvModel.
From Layout@V@ Require Import Layout.
From Bopt@V@ Require Import bopt_goal.
From BoptVCs Require Import BoptFacts BoptVectorFacts BoptPointerFacts BoptOutputFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string_scope.
'''
header=header.replace('@V@',str(a.vlen))
files=[]
for field in fields:
 if a.only and not re.search(a.only,field):continue
 branch=' left; ' if ('_entail_wit_' in field or '_return_wit_' in field) else ' '
 body=f'Lemma proof_of_{field} : {field}.\nProof.\n unfold {field};{branch}intros; pre_process; subst;\n'
 body+=' try (unfold UndefStructPredvuint8m2_t, UndefStructPredvuint16m4_t, UndefStructPredvuint32m8_t);\n csimpl; try c10_read_window; repeat c10_full_to_undef; rewrite ?Z.sub_diag, ?b_partial_zero, ?b_u64_repr, ?b_reg32_zero, ?b_reg16_zero in *; entailer!; try (c10_restore_any_window; try c10_read_window; entailer!); try (match goal with |- Z.le _ _ => rewrite Z.sub_diag; cbn; lia | |- @eq Z _ _ => rewrite Z.sub_diag; cbn; lia end).\nQed.\n'
 manual=MANUAL/(field+'.proof')
 if manual.exists():body=f'Lemma proof_of_{field} : {field}.\n'+manual.read_text()
 body+=f'Print Assumptions proof_of_{field}.\n'
 file=VCS/(field+'.v');file.write_text(header+body);files.append(file)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
 for r in ex.map(lambda f:compile(f,a.timeout),files):records.append(r);print(r['file'],r['rc'],r['seconds'],flush=True)
passed=[r for r in records if r['file'].startswith('VCs/test_rvv_') and r['rc']==0];failed=[r for r in records if r['file'].startswith('VCs/test_rvv_') and r['rc']!=0]
complete=len(files)==len(fields) and not failed
final_record=None
if complete:
 source='From Bopt'+str(a.vlen)+' Require Import bopt_goal.\n'
 source+='From BoptVCs Require Import '+' '.join(fields)+'.\n'
 source+='Module Final <: VC_Correct.\n'
 for f in fields:source+='Definition proof_of_'+f+' := '+f+'.proof_of_'+f+'.\n'
 source+='End Final.\n'
 for f in fields:source+='Print Assumptions Final.proof_of_'+f+'.\n'
 final=VCS/'FinalCheck.v';final.write_text(source);final_record=compile(final,600);records.append(final_record)
 complete=final_record['rc']==0
 if complete:
  allowed={line.split('#')[0].strip().split()[0] for line in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if line.split('#')[0].strip()}
  short={n.rsplit('.',1)[-1] for n in allowed}
  log=(RUN/'FinalCheck.log').read_text()
  assumptions=set(re.findall(r'^([A-Za-z_][A-Za-z0-9_.]*)\s*:',log,re.M))-{'Axioms'}
  bad=sorted(n for n in assumptions if n not in allowed and n not in short)
  if 'addr_of_arrow_field_inv' in log:bad.append('FORBIDDEN addr_of_arrow_field_inv')
  (RUN/'assumptions.json').write_text(json.dumps(dict(assumptions=sorted(assumptions),unexpected=bad),indent=2)+'\n')
  complete=not bad
(RUN/'status.json').write_text(json.dumps(dict(jobs=a.jobs,whole_kernel_verified=False,kind='Bopt C-shim profile replay',vlen=a.vlen,total_fields=len(fields),selected=len(files),passed=len(passed),failed=len(failed),partial=not complete,profile_complete=complete,commands=records),indent=2)+'\n')
print('VCs passed',len(passed),'failed',len(failed),'of',len(fields),'profile complete',complete,flush=True)
raise SystemExit(0 if complete else 3)
