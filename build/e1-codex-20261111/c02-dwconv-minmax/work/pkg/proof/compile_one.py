#!/usr/bin/env python3
"""Incremental diagnostic compile only; complete gate still rebuilds from source."""
import pathlib,json,subprocess,sys,time,shutil
P=pathlib.Path(__file__).resolve().parents[1];R=P.parents[4];rd=pathlib.Path(sys.argv[1]).resolve();name=sys.argv[2]
shutil.copyfile(P/'proof/coq'/(name+'.v'),rd/'Dwconv'/(name+'.v'))
flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
extra=sum((['-Q',str(rd/ns),ns] for ns in ['Dwconv','NeonLib','VektoRvv']),[])
cmd=['prlimit','--as=34359738368','timeout','1800',str(R/'.local/qcp/env-exec.sh'),'coqc','-time',*flags,*extra,str(rd/'Dwconv'/(name+'.v'))]
i=1
while (rd/(name+'-attempt'+str(i)+'.log')).exists():i+=1
start=time.time();log=rd/(name+'-attempt'+str(i)+'.log')
with log.open('wb')as stream:
 try:r=subprocess.run(cmd,stdout=stream,stderr=subprocess.STDOUT);rc=r.returncode
 except KeyboardInterrupt:rc=130
log.with_suffix('.json').write_text(json.dumps(dict(argv=cmd,rc=rc,seconds=time.time()-start),indent=2)+'\n')
print(name,'rc',rc);print(log.read_text(errors='replace')[-2000:]);raise SystemExit(rc)
