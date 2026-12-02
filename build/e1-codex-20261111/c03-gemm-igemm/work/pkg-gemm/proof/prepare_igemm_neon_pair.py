#!/usr/bin/env python3
"""Preserve entry snapshots in the approved lowered NEON IGEMM annotations."""
import argparse,hashlib,json,re,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def snapshots(text):
 bindings={'mr':'MR','nc':'N','kc':'KC','ks':'KS','a':'BA','w':'BW','c':'BC','cm_stride':'SC','cn_stride':'CN','a_offset':'OF','zero':'ZE','params':'BP'};aliases=' && '.join(k+'@pre=='+v for k,v in bindings.items())+' && '
 def fix(m):
  t=m[0]
  if re.match(r'/\*@\s*(Inv|Assert)\b',t):t=t.replace('packed_wf(',aliases+'packed_wf(',1)
  return t
 result=re.sub(r'/\*@.*?\*/',fix,text,flags=re.S);assert re.sub(r'/\*@.*?\*/','',result,flags=re.S)==re.sub(r'/\*@.*?\*/','',text,flags=re.S);return result

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--lowering-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--execute',action='store_true');ap.add_argument('--seconds',type=int,default=7000);ap.add_argument('--memory-gib',type=int,choices=[64],default=64);a=ap.parse_args();assert a.jobs==32 and 0<a.seconds<=7200;D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);cmd=[sys.executable,str(P/'proof/prepare_neon_units.py'),'--kernel','igemm','--functional','--jobs','32','--memory-gib','64','--lowering-dir',str(a.lowering_dir.resolve()),'--run-dir',str(D/'base')];r=subprocess.run(cmd,timeout=300);assert r.returncode==3;rstate=json.loads((D/'base/prepared-status.json').read_text());src=(D/'base/unit.c').read_text();target=json.loads((P/'proof/generation-targets.json').read_text())['neon-igemm-functional'];assert hashlib.sha256(src.encode()).hexdigest()==target['unit_sha256'];text=snapshots(src);(D/'unit.c').write_text(text);q=rstate['qcp_argv'][:];q=[('--input-file='+str(D/'unit.c'))if x.startswith('--input-file=')else('--coq-output-dir='+str(D/'goal'))if x.startswith('--coq-output-dir=')else('--coq-logic-path=C03Msg35Alias')if x.startswith('--coq-logic-path=')else x for x in q];q[q.index('/usr/bin/timeout')+2]=str(a.seconds);state=dict(rc=3,partial=True,formal_complete=False,qcp_executed=False,unit_sha256=hashlib.sha256(text.encode()).hexdigest(),annotation_only=True,base_unit_sha256=target['unit_sha256'],argv=[sys.executable,*sys.argv],commands=[dict(argv=cmd,rc=r.returncode)],qcp_argv=q);(D/'prepared-status.json').write_text(json.dumps(state,indent=2)+'\n')
 if not a.execute:return 3
 state['qcp_executed']=True;t=time.monotonic()
 with(D/'qcp.stdout').open('w')as out,(D/'qcp.stderr').open('w')as err:r=subprocess.run(q,stdout=out,stderr=err,timeout=a.seconds+30)
 state.update(qcp_rc=r.returncode,seconds=time.monotonic()-t,rc=3 if r.returncode==0 else 1);(D/'generation-status.json').write_text(json.dumps(state,indent=2)+'\n');return state['rc']
if __name__=='__main__':raise SystemExit(main())
