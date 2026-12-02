#!/usr/bin/env python3
"""Generate the actual annotated NEON unit and its QCP obligations."""
import pathlib,json,subprocess,resource,time,argparse,sys
from gen_neon_kernel import generate
P=pathlib.Path(__file__).resolve().parents[1];ROOT=__import__("environment").ROOT
def verify(rd):
 rd=pathlib.Path(rd).resolve();assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True);L=pathlib.Path(json.loads((P/'ledger.json').read_text())['library']['path']);st=dict(scope='NEON symbolic execution only',partial=True,whole_pair_verified=False,rc=1,commands=[])
 def lim():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,32*1024**3))
 try:
  generate(rd)
  cmd=[str(ROOT/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(rd/'flat.c'),'--coq-output-dir='+str(rd),'--coq-logic-path=C12Neon','-slp',str(P/'proof/strategies'),'c12_arrays','-slp',str(L/'neon/strategies'),'neon_array'];start=time.time()
  with (rd/'qcp.log').open('w')as log:r=subprocess.run(cmd,cwd=rd,stdout=log,stderr=subprocess.STDOUT,timeout=900,preexec_fn=lim)
  st['commands'].append(dict(argv=cmd,rc=r.returncode,seconds=time.time()-start));assert r.returncode==0
  assert 'Successfully finished symbolic execution'in(rd/'qcp.log').read_text()
  st['rc']=3
 except Exception as e:st['error']=repr(e)
 finally:(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return st
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--run-dir',required=True);a=ap.parse_args();sys.exit(verify(a.run_dir)['rc'])
