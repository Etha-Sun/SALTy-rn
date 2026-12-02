#!/usr/bin/env python3
"""Replay all actual fields of the approved R58 integer positive control."""
import os,argparse,concurrent.futures as cf,hashlib,json,re,shutil,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--models-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--regenerate',action='store_true');a=ap.parse_args();assert a.jobs==32
 ledger=json.loads((P/'ledger.json').read_text());assert all(hashlib.sha256((P/f).read_bytes()).hexdigest()==h for f,h in ledger['package_files'].items()if f.startswith(('proof/diagnostics/msg31-r58-scope/','proof/diagnostics/msg30-merge-scope/','tools/rvv_ptr_lower-v1.23.2/'))or f=='proof/replay_r58_scope.py');assert all(hashlib.sha256(Path(f).read_bytes()).hexdigest()==h for f,h in ledger['external_tools'].items())
 B=P/'proof/diagnostics/msg31-r58-scope';SB=P/'proof/diagnostics/msg30-merge-scope';M=json.loads((B/'manifest.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();assert all(sha(B/f)==h for f,h in M['files'].items());D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);models=a.models_dir.resolve();ms=json.loads((models/'status.json').read_text());assert ms['models_passed']and not ms['failed'];assert all(sha(models/e['source'])==e['sha256']for e in ms['modules'].values());env=json.loads((P/'environment.json').read_text());st=dict(argv=[sys.executable,*sys.argv],jobs=32,partial=True,formal_complete=False,positive_kernel_fields=0,rc=1,scope=M['scope'],manifest_sha256=sha(B/'manifest.json'),commands=[],compiled=[],failed=[]);start=time.monotonic()
 base=['/usr/bin/prlimit','--as=34359738368','--','/usr/bin/timeout','--kill-after=10','240',env['env_exec'],*env['coq_flags']]
 for group in sorted({e['group']for e in ms['modules'].values()}):base+=['-Q',str(models/(group or'Root')),group]
 for group in ['C03Memory','neon_array']:base+=['-Q',str(models/group),group]
 for name,g in M['profiles'].items():(D/name).mkdir();base+=['-Q',str(D/name),g['coq_namespace']]
 st['base_argv']=base
 def save():st['seconds']=time.monotonic()-start;(D/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 def run(cmd,log,limit):
  t=time.monotonic()
  try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=limit,env=dict(os.environ,RVV_PTR_LOWER_REPO=env['toolchain_root']));rc,out=r.returncode,r.stdout+r.stderr
  except subprocess.TimeoutExpired as e:rc,out=124,((e.stdout or b'')+(e.stderr or b'')).decode(errors='replace')
  log.write_text(out);return dict(argv=cmd,rc=rc,seconds=time.monotonic()-t,log=str(log.relative_to(D)))
 save()
 if a.regenerate:
  T=P/M['tool_directory'];cmd=['/usr/bin/timeout','--kill-after=10','180',sys.executable,str(T/'rvv_ptr_lower.py'),str(B/'input.c'),'--isa','neon','--preprocessed','--entry','merge_scope_probe','--do-while-normalise','--out-dir',str(D/'lowered')];r=run(cmd,D/'lower.log',210);st['commands'].append(r);assert r['rc']==0 and sha(D/'lowered/input.normalized.c')==sha(B/'input.normalized.c')
  normalized=(D/'lowered/input.normalized.c').read_text()
  for name in M['profiles']:
   old=(SB/name/'unit.c').read_text();prefix,tail=old.split('void merge_scope_probe(',1);contract=re.search(r'/\*@ With.*?\*/',tail,re.S)[0];inv=re.search(r'/\*@ Assert (.*?) \*/',tail,re.S)[1];generated=prefix+normalized.replace('{ int i=n;',contract+'\n{ int i=n;').replace('while (1)','/*@ Inv '+inv+' */\nwhile (1)');assert generated==(B/name/'unit.c').read_text()
  def native(it):
   name,g=it;R=D/name;shutil.copyfile(B/name/'unit.c',R/'unit.c');cmd=['/usr/bin/time','-v','/usr/bin/prlimit','--as=68719476736','--','/usr/bin/timeout','--kill-after=10','60',env['env_exec'],'qcp','--arch=64','--endian=little','--no-float-finite-vc','--strategy-application-limit','4096','--input-file='+str(R/'unit.c'),'--coq-output-dir='+str(R/'generated'),'--coq-logic-path='+g['qcp_namespace'],'-slp',str(SB/'strategies'),'C03Memory','-slp',str(SB/'neon-strategies'),'neon_array'];r=run(cmd,R/'qcp.log',80);r['goal_bytes_identical']=r['rc']==0 and sha(R/'generated/unit_goal.v')==g['goal_sha256'];return name,r
  with cf.ThreadPoolExecutor(max_workers=32)as pool:
   for name,r in pool.map(native,M['profiles'].items()):st['commands'].append(r);st['compiled'if r['goal_bytes_identical']else'failed'].append('native/'+name);save()
  if st['failed']:return 1
 for name in M['profiles']:
  for f in ['unit_goal.v','Proof.v']:shutil.copyfile(B/name/f,D/name/f)
 for file in ['unit_goal.v','Proof.v']:
  with cf.ThreadPoolExecutor(max_workers=32)as pool:
   fs={pool.submit(run,base+[str(D/name/file)],D/name/Path(file).with_suffix('.log'),260):name for name in M['profiles']}
   for fut in cf.as_completed(fs):
    name=fs[fut];r=fut.result();st['commands'].append(r);st['compiled'if r['rc']==0 else'failed'].append(name+'/'+file);save()
  if st['failed']:return 1
 audit=''.join('Require '+g['coq_namespace']+'.Proof.\n'for g in M['profiles'].values())+'Set Printing All.\n'
 for name,g in M['profiles'].items():
  for prop in g['fields']:audit+='Definition checked_'+name+'_'+prop+' : '+g['coq_namespace']+'.unit_goal.'+prop+' := '+g['coq_namespace']+'.Proof.proof_of_'+prop+'.\nPrint Assumptions '+g['coq_namespace']+'.Proof.proof_of_'+prop+'.\n'
 (D/'Audit.v').write_text(audit);r=run(base+[str(D/'Audit.v')],D/'Audit.log',260);st['commands'].append(r);log=(D/'Audit.log').read_text();names={m[1]for l in log.splitlines()if(m:=re.match(r'^(\S+)\s*:',l))and not l.startswith('Axioms')};allow={x.split('#',1)[0].strip()for x in(P/'proof/assumptions-allowlist.txt').read_text().splitlines()};st['queries']=log.count('Axioms:')+log.count('Closed under the global context');st['assumptions']=sorted(names);st['actual_fields_checked']=r['rc']==0 and st['queries']==36 and not names-allow and 'addr_of_arrow_field_inv'not in log;st['rc']=3 if st['actual_fields_checked']and not st['failed']else 1;save();print('R58 actual integer fields checked',st['actual_fields_checked']);return st['rc']
if __name__=='__main__':sys.exit(main())
