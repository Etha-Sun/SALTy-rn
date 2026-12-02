#!/usr/bin/env python3
"""Generate VCs for the same-body, two-original-call named-result contract."""
import pathlib,subprocess,json,time,sys
P=pathlib.Path(__file__).resolve().parents[1];R=P.parents[4]
isa=sys.argv[1];public=len(sys.argv)>3 and sys.argv[3]=='public';run=pathlib.Path(sys.argv[2]).resolve();run.mkdir(parents=True,exist_ok=True)
assert isa in ['rvv128','rvv256','rvv512']and not any(run.iterdir())
commands=[]
def go(cmd,tag,limit):
 start=time.time();q=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=limit)
 (run/(tag+'.log')).write_bytes(q.stdout+q.stderr)
 commands.append(dict(argv=list(map(str,cmd)),rc=q.returncode,seconds=time.time()-start));return q.returncode
rc=go(['gcc','-E','-P','-CC','-nostdinc',(P/'spec'/('pair-'+isa+'.c')if public else P/'proof/pair'/isa/'kernel.c'),'-o',run/'kernel.i'],'cpp',120)
if not rc:
 rc=go(['prlimit','--as=34359738368','timeout','600',R/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--strategy-application-limit=8192','--input-file='+str(run/'kernel.i'),'--coq-output-dir='+str(run/'generated'),'--coq-logic-path='+('DwconvClaim'if public else'DwconvPair')+isa[3:],'-slp',P/'contracts/model','Dwconv','-slp',P/'proof/c','Dwconv'],'qcp',650)
(run/'status.json').write_text(json.dumps(dict(isa=isa,public_claim=public,commands=commands,qcp_rc=rc,partial=True,rc=3 if rc==0 else 1),indent=2)+'\n')
print(isa,'pair QCP',rc,flush=True)
if rc:print((run/('qcp.log'if(run/'qcp.log').exists()else'cpp.log')).read_text()[-1800:])
raise SystemExit(3 if not rc else 1)
