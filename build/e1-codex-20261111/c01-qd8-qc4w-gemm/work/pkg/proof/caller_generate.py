#!/usr/bin/env python3
import argparse,json,pathlib,subprocess,sys
P=pathlib.Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args();assert a.jobs==32
 r=a.run_dir.resolve();r.mkdir(parents=True);(r/'out').mkdir()
 root=pathlib.Path(json.loads((P/'ledger.json').read_text())['tools']['repo_root'])
 pp=['gcc','-E','-P','-CC','-nostdinc',P/'spec.c','-o',r/'unit.i']
 v=subprocess.run(list(map(str,pp)),capture_output=True,timeout=60);(r/'preprocess.log').write_bytes(v.stdout+v.stderr);assert v.returncode==0
 cmd=['prlimit','--as=34359738368','--',root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(r/'unit.i'),'--coq-output-dir='+str(r/'out'),'--coq-logic-path=Qd8Caller']
 v=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=180);(r/'qcp.log').write_bytes(v.stdout+v.stderr);(r/'status.json').write_text(json.dumps(dict(argv=list(map(str,cmd)),preprocess=list(map(str,pp)),rc=v.returncode,jobs=32,scope='caller generation; full source-body closure still required'),indent=2));print('caller generation rc',v.returncode);print((v.stdout+v.stderr).decode()[-2200:]);return v.returncode
if __name__=='__main__':sys.exit(main())
