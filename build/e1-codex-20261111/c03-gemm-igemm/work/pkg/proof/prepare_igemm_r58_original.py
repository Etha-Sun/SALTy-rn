#!/usr/bin/env python3
"""Regenerate frozen Bopt IGEMM with the approved, pinned R58 rule."""
import argparse,collections,hashlib,json,os,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);a=ap.parse_args();assert a.jobs==32
 D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);ledger=json.loads((P/'ledger.json').read_text());assert all(sha(Path(f))==h for f,h in ledger['external_tools'].items());policy=ledger['igemm_r58_lowering'];T=P/policy['tool_directory'];assert all(sha(P/f)==h for f,h in policy['files'].items());S=P/'impl/f32-igemm-minmax.Bopt-rvv.c';assert sha(S)==ledger['package_files'][str(S.relative_to(P))]
 env=json.loads((P/'environment.json').read_text());cmd=['/usr/bin/timeout','--kill-after=10','180',sys.executable,str(T/'rvv_ptr_lower.py'),str(S),'--entry','test_rvv','--config',str(T/'config.json'),'--do-while-normalise','--out-dir',str(D/'lowered')];t=time.monotonic();r=subprocess.run(cmd,env=dict(os.environ,RVV_PTR_LOWER_REPO=env['toolchain_root']),capture_output=True,text=True,timeout=210);(D/'lower.stdout').write_text(r.stdout);(D/'lower.stderr').write_text(r.stderr);st=dict(argv=cmd,environment={'RVV_PTR_LOWER_REPO':env['toolchain_root']},jobs=32,rc=r.returncode,partial=True,formal_complete=False,seconds=time.monotonic()-t,kernels={})
 if r.returncode==0:
  log=json.loads((D/'lowered'/ (S.stem+'.lowering.json')).read_text());assert not log['rejections'];counts=dict(collections.Counter(e['rule']for e in log['rewrites']));assert counts['R58']==9
  out=D/'lowered'/(S.stem+'.lowered.c');assert sha(out)==policy['expected_lowered_sha256'];st['kernels']['f32-igemm-minmax.Bopt-rvv']=dict(source_sha256=sha(S),output=str(out.relative_to(D)),lowered_sha256=sha(out),do_while_normalise=True,tool=policy,rule_counts=counts)
 (D/'status.json').write_text(json.dumps(st,indent=2)+'\n');print('lower rc',r.returncode);return r.returncode
if __name__=='__main__':sys.exit(main())
