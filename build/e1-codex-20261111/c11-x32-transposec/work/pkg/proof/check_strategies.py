#!/usr/bin/env python3
"""Generate and compile all local resource strategies and audit their assumptions."""
import argparse,json,os,re,shutil,subprocess,sys,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,required=True);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();assert a.jobs==32
 d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True);root=toolchain_root()
 status=dict(command=sys.argv,jobs=a.jobs,steps=[],rc=1)
 env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env['PATH']
 def run(cmd,tag):
  cmd=['prlimit','--as=34359738368','--','timeout','600',*map(str,cmd)];t=time.monotonic();r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True);out=r.stdout+r.stderr;(d/(tag+'.log')).write_text(out);status['steps'].append(dict(command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3)));(d/'status.json').write_text(json.dumps(status,indent=2)+'\n');assert r.returncode==0,tag;return out
 try:
  run([root/'.local/qcp/env-exec.sh','StrategyCheck','--arch=64','--endian=little','--input-file='+str(PKG/'proof/lib/arrays.strategies'),'--coq-output-dir='+str(d),'--coq-logic-path=ArrayStrategies','-slp',str(PKG/'proof/lib'),'ArrayStrategies'],'generate')
  shutil.copyfile(PKG/'proof/lib/arrays_strategy_proof.v',d/'arrays_strategy_proof.v')
  f=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];f[0]=str(root/'.local/qcp/runtime/bin/qcp-env');f+=['-Q',str(d),'ArrayStrategies']
  run([*f,d/'arrays_strategy_goal.v'],'goal')
  out=run([*f,d/'arrays_strategy_proof.v'],'proof')
  assert 'addr_of_arrow_field_inv' not in out
  allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
  short=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',out,re.M))-{'Axioms'};resolved={}
  for n in short:
   candidates={x for x in allowed if x==n or x.endswith('.'+n)};assert len(candidates)==1,(n,candidates);resolved[n]=candidates.pop()
  status.update(rc=3,fields=4,assumptions=resolved)
 except Exception as e:status['error']=str(e)
 (d/'status.json').write_text(json.dumps(status,indent=2)+'\n');print(json.dumps(status,indent=2));return status['rc']
if __name__=='__main__':raise SystemExit(main())
