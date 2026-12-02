#!/usr/bin/env python3
"""Generate actual kernel goals; never labels generation as a complete proof."""
import pathlib,subprocess,json,time,sys
P=pathlib.Path(__file__).resolve().parents[1];R=P.parents[4]
limit=int(sys.argv[3]) if len(sys.argv)>3 else 600
isa=sys.argv[1];run=pathlib.Path(sys.argv[2]).resolve();run.mkdir(parents=True,exist_ok=True)
if any(run.iterdir()):raise SystemExit('empty directory required')
commands=[]
def execute(cmd,tag,limit):
 start=time.time();r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=limit)
 (run/(tag+'.log')).write_bytes(r.stdout+r.stderr);commands.append(dict(argv=list(map(str,cmd)),rc=r.returncode,seconds=time.time()-start));return r.returncode
rc=execute(['gcc','-E','-P','-CC','-nostdinc',P/'proof/units'/isa/'kernel.c','-o',run/'kernel.i'],'cpp',120)
if not rc:
 rc=execute(['prlimit','--as=34359738368','timeout',str(limit),R/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--strategy-application-limit=8192','--input-file='+str(run/'kernel.i'),'--coq-output-dir='+str(run/'generated'),'--coq-logic-path='+('DwconvNeon' if isa=='neon' else 'DwconvRvv'+isa[3:]),'-slp',P/'contracts/model','Dwconv','-slp',P/'proof/c','Dwconv'],'qcp',limit+20)
(run/'status.json').write_text(json.dumps(dict(isa=isa,commands=commands,qcp_rc=rc,partial=True,passed=False,rc=3 if not rc else 1),indent=2)+'\n')
print('QCP rc',rc);print((run/'qcp.log').read_text()[-1600:])
raise SystemExit(3 if not rc else 1)
