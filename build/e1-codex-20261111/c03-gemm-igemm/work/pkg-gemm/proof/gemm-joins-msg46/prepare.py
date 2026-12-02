#!/usr/bin/env python3
"""Strictly rebuild MSG46 annotations; QCP execution is explicit and supervisor-only."""
import argparse,collections,hashlib,json,os,subprocess,sys,time
from pathlib import Path
D=Path(__file__).resolve().parent;P=D.parents[1]
sys.path.insert(0,str(D));from opaque import build
sys.path.insert(0,str(P/'proof'));from rvv_functional import tokens
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--vlen',type=int,choices=[128,256,512],default=128);ap.add_argument('--lowering-dir',type=Path);ap.add_argument('--jobs',type=int,choices=[8,32],default=8);ap.add_argument('--seconds',type=int,default=86400);ap.add_argument('--memory-gib',type=int,choices=[64,192],default=192);ap.add_argument('--supervisor-long',action='store_true');m=ap.add_mutually_exclusive_group(required=True);m.add_argument('--prepare-only',action='store_true');m.add_argument('--execute',action='store_true');a=ap.parse_args()
 assert 0<a.seconds<=172800
 if a.execute:assert a.supervisor_long,'Full generation is supervisor-only'
 R=a.run_dir.resolve();R.mkdir(parents=True,exist_ok=False)
 status=dict(argv=[sys.executable,*sys.argv],rc=1,partial=True,formal_complete=False,prepared=False,qcp_executed=False,jobs=a.jobs,positive_kernel_field_credits=0)
 def save():(R/'status.json').write_text(json.dumps(status,indent=2)+'\n')
 save();manifest=json.loads((D/'targets.json').read_text())
 for path,h in manifest['files'].items():assert sha(P/path)==h,path
 for path,h in manifest['parent_files'].items():assert sha(P/path)==h,path
 lower=a.lowering_dir.resolve()if a.lowering_dir else R/'lowering'
 commands=[]
 environment=json.loads((D/'environment-pins.json').read_text())
 for path,h in environment['used_tools'].items():assert sha(Path(path))==h,path
 if a.lowering_dir is None:
  lower.mkdir(exist_ok=False);ledger=json.loads((P/'ledger.json').read_text());policy=ledger['gemm_r58_lowering'];T=P/policy['tool_directory'];S=P/'impl/f32-gemm-minmax.Bopt-rvv.c'
  assert sha(S)==ledger['package_files'][str(S.relative_to(P))]
  for path,h in policy['files'].items():assert sha(P/path)==h,path
  cmd=[sys.executable,str(T/'rvv_ptr_lower.py'),str(S),'--entry','test_rvv','--config',str(T/'config.json'),'--do-while-normalise','--out-dir',str(lower/'lowered')];commands.append(cmd)
  env=json.loads((P/'environment.json').read_text());r=subprocess.run(cmd,env=dict(os.environ,RVV_PTR_LOWER_REPO=env['toolchain_root']),capture_output=True,text=True,timeout=180);(R/'lowering.log').write_text(r.stdout+r.stderr);assert r.returncode==0,r.returncode
  log=json.loads((lower/'lowered'/(S.stem+'.lowering.json')).read_text());assert not log['rejections'];counts=dict(collections.Counter(e['rule']for e in log['rewrites']));assert counts['R58']==12
  out=lower/'lowered'/(S.stem+'.lowered.c');assert sha(out)==policy['expected_lowered_sha256']
  (lower/'status.json').write_text(json.dumps(dict(kernels={'f32-gemm-minmax.Bopt-rvv':dict(source_sha256=sha(S),output=str(out.relative_to(lower)),lowered_sha256=sha(out),do_while_normalise=True,rule_counts=counts)},argv=cmd,rc=0,approved_R58=True,environment_pins=environment),indent=2)+'\n')
 # The inherited preparer has a metadata assertion jobs==32 but does no parallel
 # proof work in prepare-only mode. All actual QCP work below is a single process.
 cmd=[sys.executable,str(P/'proof/gemm-entry-context-msg45/prepare_units.py'),'--run-dir',str(R/'base'),'--lowering-dir',str(lower),'--jobs','32','--vlen',str(a.vlen),'--do-while-normalise','--vl-context','--seconds','600','--memory-gib','64'];commands.append(cmd)
 r=subprocess.run(cmd,capture_output=True,text=True,timeout=120);(R/'base-prepare.log').write_text(r.stdout+r.stderr);assert r.returncode==3,r.returncode
 baseline=(R/'base/unit.c').read_text();unit,audit,history=build(baseline,a.vlen)
 assert history==(D/'History.v').read_text()
 assert tokens(unit)==tokens(baseline)
 def contract(s):return s.split('void test_rvv(',1)[1].split('/*@ With',1)[1].split('*/',1)[0]
 assert contract(unit)==contract(baseline)
 (R/'unit.c').write_text(unit);assert sha(R/'unit.c')==manifest['targets'][str(a.vlen)]['unit_sha256']
 (R/'annotation-audit.json').write_text(json.dumps(audit,indent=2)+'\n')
 from resource_run import command
 argv=command(R/'unit.c',R/'generation',a.vlen)
 status.update(rc=3,prepared=True,qcp_executed=False,preflight_passed=True,preparation_commands=commands,qcp_argv=argv,C_tokens_unchanged=True,public_contract_unchanged=True,unit_sha256=sha(R/'unit.c'),history_sha256=sha(D/'History.v'),new_assertions=audit['new_assertions'],strengthened_assertions=audit['strengthened_assertions'],memory_bytes=a.memory_gib*1024**3,seconds_limit=a.seconds,resource_method='Python os.wait4 rusage; monotonic wall clock; child RLIMIT_AS; process-group timeout',history_native_definitional_equalities=24);save()
 if not a.execute:return 3
 from resource_run import run
 status.update(qcp_executed=True,running=True);save()
 result=run(R/'unit.c',R/'generation',a.seconds,a.memory_gib,a.vlen)
 status.update(running=False,generation=result,rc=3 if result['qcp_rc']==0 else 1,attempt_finished=True);save();return status['rc']
if __name__=='__main__':sys.exit(main())
