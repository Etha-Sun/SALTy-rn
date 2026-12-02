#!/usr/bin/env python3
"""MSG43 annotation-only target preparation or supervisor full regeneration."""
from pathlib import Path
import argparse,hashlib,json,subprocess,sys,time
P=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--vlen',type=int,choices=[128,256,512]);ap.add_argument('--regenerate',dest='regenerate_vl_context',action='store_true');ap.add_argument('--supervisor-long',action='store_true');ap.add_argument('--qcp-seconds',type=int,default=43200);a=ap.parse_args();assert a.jobs==32 and 0<a.qcp_seconds<=86400;assert not a.regenerate_vl_context or a.supervisor_long
 D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);start=time.monotonic();st=dict(argv=[sys.executable,*sys.argv],rc=1,jobs=32,partial=True,formal_complete=False,passed=False,commands=[],blocked=[],scope='MSG43 cursor guard annotation repair; unchanged original C017b/C018 GEMM',main_result='original kernels are not bitwise equivalent: preserved NaN-bit counterexample',inherited_field_credits=0)
 def save():
  st['seconds']=time.monotonic()-start;q=D/'status.tmp';q.write_text(json.dumps(st,indent=2)+'\n');q.replace(D/'status.json')
 save()
 try:
  L=json.loads((P/'ledger.json').read_text());assert all(sha(Path(f))==h for f,h in L['external_tools'].items());st['inherited_ledger_sha256']=sha(P/'ledger.json');from gemm_cursor_context import execute;return execute(P,D,a,st,save)
 except Exception as ex:st.update(rc=1,error=repr(ex),attempt_finished=True);save();raise
if __name__=='__main__':sys.exit(main())
