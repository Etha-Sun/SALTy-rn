"""Fresh QCP generation and full checked-source Coq replay; no object reuse."""
from pathlib import Path
import json,shutil,hashlib,re,subprocess,concurrent.futures,time
from paths import ROOT
P=Path(__file__).resolve().parents[1];K=P/'proof/kernel'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,s):
 q=p.with_suffix(p.suffix+'.tmp');q.write_text(json.dumps(s,indent=2)+'\n');q.replace(p)
def audit(text,expected,allow):
 aliases={x:'CNotation.'+x for x in ['sizeof_struct_type','sizeof_union_type','sizeof_enum_type','sizeof_alias_type','eval_addr_expr','eval_addr_expr_congr','RE_addr_of_congr','LE_arrow_field_congr','rvalue_expr_equiv']};aliases.update(eval_addr='SeparationLogic.Snaive_C_Rules64.eval_addr',functional_extensionality_dep='FunctionalExtensionality.functional_extensionality_dep');seen={aliases.get(x[1],x[1])for x in re.finditer(r'^(\S+)\s*:',text,re.M)if x[1]!='Axioms'};blocks=text.count('Axioms:')+text.count('Closed under the global context');return dict(passed=blocks==expected and seen<=allow and not any('addr_of_arrow_field_inv'in x for x in seen),blocks=blocks,expected_blocks=expected,axioms=sorted(seen),unapproved=sorted(seen-allow))
def validate(m):
 qroot=ROOT/'.local/qcp/QCP-V2.1.4/Rocq'
 lib=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6.6'
 for n,p in [('C04Spec.Model',P/'spec/Model.v'),('C04Spec.CounterexampleWitness',P/'spec/CounterexampleWitness.v'),('NeonLib.NeonLib',lib/'neon/NeonLib.v'),('VektoRvv.RvvModel',lib/'rvv/RvvModel.v')]:assert m['modules'][n]['sha256']==sha(p),n
 for f,h in m['qcp_external_files_sha256'].items():assert sha(qroot/f)==h,f
 allow={x.split('#')[0].strip().split()[0]for x in(K/'assumptions-allowlist.txt').read_text().splitlines()if x.split('#')[0].strip()}
 assert (K/'assumptions-allowlist.txt').read_bytes()==(ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_bytes()
 for n,r in m['modules'].items():
  src=K/r['path'];assert sha(src)==r['sha256'],n
  raw=re.sub(r'\(\*.*?\*\)',' ',src.read_text(),flags=re.S)
  assert not re.search(r'\b(?:Admitted|admit|Abort|addr_of_arrow_field_inv)\b|\btimeout\s+\d',raw),n
 # Independently check complete actual VC_Correct coverage and the 96 joint
 # audit roots, in addition to Coq's structural module-type checking.
 units=[('C04Assembled.CompleteUnit','C04Generated.unit_goal',1577)]+[(f'C04AssembledB{v}.CompleteUnit',f'C04BGoal{v}.unit_goal',3120)for v in [128,256,512]]+[(f'C04SymCmp{v}.CompleteCall',f'C04SymGoal{v}.unit_goal',30)for v in [128,256,512]]
 for root,goal,count in units:
  actual=re.findall(r'^Axiom (proof_of_\w+) : \w+\.',(K/m['modules'][goal]['path']).read_text(),re.M)
  checked=(K/m['modules'][root]['path']).read_text();assert f'Module Complete <: {goal}.VC_Correct.'in checked
  assigned=re.findall(r'^Definition (proof_of_\w+)\s*:',checked,re.M);assert len(actual)==count and sorted(assigned)==sorted(actual),(root,'incomplete VC_Correct coverage')
 for v in [128,256,512]:
  for i in range(32):
   source=(K/m['modules'][f'C04SymJoint{v}.Audit{i:02d}']['path']).read_text()
   assert f'C04AAudit.Audit{i:02d}.checked_chunk'in source and f'C04AssembledB{v}.Audit{i:02d}.checked_chunk'in source
   assert (f'C04SymCmp{v}.CompleteCall.checked_call_unit'in source)==(i==0)
 for u in m['inputs']:
  for f,h in u['package_files_sha256'].items():assert sha(K/u['path']/f)==h,(u['name'],f)
 return qroot,allow
def qcp_replay(rd,m,jobs):
 rd.mkdir();st=dict(jobs=jobs,partial=True,rc=1,phase='generating',commands=[]);write(rd/'status.json',st)
 def run(u):
  out=rd/u['name'];shutil.copytree(K/u['path'],out);(out/'goals').mkdir()
  cmd=['/usr/bin/prlimit','--as=68719476736','--core=0:0','--','/usr/bin/timeout','--kill-after=10s',str(u['timeout_seconds']),str(ROOT/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--strategy-application-limit=512','--input-file='+str(out/'unit.c'),'--coq-output-dir='+str(out/'goals'),'--coq-logic-path=C04Diagnostic','-slp',str(out)]
  if u['strategy']:cmd.append(u['strategy'])
  cmd.append('--no-exec-info');t=time.monotonic()
  with(out/'qcp.stdout').open('w')as so,(out/'qcp.stderr').open('w')as se:r=subprocess.run(cmd,cwd=out,stdout=so,stderr=se)
  rec=dict(unit=u['name'],command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
  if not r.returncode:
   text=(out/'goals/unit_goal.v').read_text()
   if u['normalize_A_strategy_namespace']:text=text.replace('From neon_array Require Import memory_strategy_', 'From memory Require Import memory_strategy_')
   expected=(K/m['modules'][u['goal_module']]['path']).read_text();rec['exact_generated_goal_equal']=text==expected
   if text!=expected:rec['rc']=1
  return rec
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
  for f in concurrent.futures.as_completed([pool.submit(run,u)for u in m['inputs']]):st['commands'].append(f.result());write(rd/'status.json',st)
 st.update(phase='finished',rc=3 if len(st['commands'])==8 and all(x['rc']==0 for x in st['commands'])else 1);write(rd/'status.json',st);assert st['rc']==3,'QCP generation or exact goal replay failed';return st
def coq_replay(rd,m,jobs,roots=None):
 qroot,allow=validate(m);rd.mkdir();(rd/'coq').mkdir();(rd/'logs').mkdir();nodes=m['modules'];needed=set()
 def visit(n):
  if n in needed or n not in nodes:return
  needed.add(n)
  for dep in nodes[n]['dependencies']:visit(dep)
 if roots is None:roots=[f'C04SymKernel{v}.CallClosure'for v in [128,256,512]]+[f'C04SymJoint{v}.Audit{i:02d}'for v in [128,256,512]for i in range(32)]
 for n in roots:assert n in nodes;visit(n)
 for n in needed:
  target=rd/nodes[n]['path'];target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(K/nodes[n]['path'],target)
 base=['/usr/bin/prlimit','--as=68719476736','--core=0:0','--','/usr/bin/timeout','--kill-after=10s','900',str(ROOT/'.local/qcp/env-exec.sh'),'qcp-env','coqc','-q']
 for ns,p in m['external_loadpaths'].items():base+=['-R',str(qroot/p),ns]
 base+=['-R',str(rd/'coq'),''];st=dict(jobs=jobs,memory_gib=64,partial=True,rc=1,phase='compiling',total=len(needed),results=[],roots=roots,compiled=0)
 def dump():write(rd/'status.json',st)
 def run(n):
  r=nodes[n];src=rd/r['path'];cmd=list(base);cmd[cmd.index('900')]='2700'if r.get('kind')=='goal'or n.endswith('.unit_goal')else('1800'if r.get('kind')=='assembly'or n.endswith(('.CompleteUnit','.CompleteCall'))else'900');cmd+=[str(src)];t=time.monotonic();label=rd/'logs'/n.replace('.','_')
  with label.with_suffix('.stdout').open('w')as so,label.with_suffix('.stderr').open('w')as se:c=subprocess.run(cmd,cwd=rd,stdout=so,stderr=se)
  rec=dict(module=n,command=cmd,coqc_rc=c.returncode,rc=c.returncode,seconds=time.monotonic()-t,source_sha256=r['sha256']);expected=len(re.findall(r'\bPrint\s+Assumptions\b',re.sub(r'\(\*.*?\*\)',' ',src.read_text(),flags=re.S)))
  if not c.returncode and expected:
   rec['assumptions_audit']=audit(label.with_suffix('.stdout').read_text(),expected,allow)
   if not rec['assumptions_audit']['passed']:rec['rc']=1
  return rec
 pending=set(needed);done=set();failed=False;dump()
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
  running={}
  while pending or running:
   ready=sorted(n for n in pending if all(d in done or d not in needed for d in nodes[n]['dependencies']))
   for n in ready[:jobs-len(running)]:pending.remove(n);running[pool.submit(run,n)]=n
   if not running:failed=bool(pending);break
   finished,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
   for f in finished:
    n=running.pop(f);r=f.result();st['results'].append(r)
    if r['rc']==0:done.add(n)
    else:failed=True
   st['compiled']=len(done);dump()
   if failed:
    for f,n in running.items():st['results'].append(f.result())
    break
 ok=not failed and done==needed;st.update(phase='finished',rc=3 if ok else 1,source_closure_checked=ok);dump();assert ok,'Coq source closure failed; see kernel/Coq/status.json';return st
