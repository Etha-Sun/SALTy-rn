#!/usr/bin/env python3
"""Incremental diagnostics only. This script never certifies a kernel."""
import argparse,json,os,resource,shutil,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--file',required=True);a=p.parse_args()
root=a.repo.resolve();rd=a.run_dir.resolve();src=Path(__file__).resolve().parent/'coq'/a.file;dst=rd/'own'/a.file
shutil.copyfile(src,dst);flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];base=[]
for d,n in [('rvv','VektoRvv'),('neon','NeonLib'),('own','C28')]:base+=['-Q',str(rd/d),n]
cmd=['timeout','180','prlimit','--as=34359738368','--',str(root/'.local/qcp/env-exec.sh'),*flags,'-time',*base,str(dst)]
stamp=str(time.time_ns());label='dev-'+src.stem+'-'+stamp
t=time.monotonic()
with (rd/(label+'.log')).open('w')as log:
 z=subprocess.run(cmd,cwd=rd,stdout=log,stderr=subprocess.STDOUT,text=True)
text=(rd/(label+'.log')).read_text()
(rd/(label+'.json')).write_text(json.dumps(dict(argv=cmd,rc=z.returncode,seconds=time.monotonic()-t,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,partial=True),indent=2)+'\n')
print(text[-3000:]);print('rc',z.returncode)
raise SystemExit(z.returncode)
