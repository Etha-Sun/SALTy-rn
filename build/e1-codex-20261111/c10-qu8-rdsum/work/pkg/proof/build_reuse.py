"""Compile reused mathematical NEON loop lemmas against current models."""
import argparse, concurrent.futures, hashlib, json, re, resource, shutil, subprocess, time
from pathlib import Path
from paths import PKG, REPO
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--support',required=True);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
S=Path(a.support).resolve();R=Path(a.run_dir).resolve();R.mkdir(parents=True,exist_ok=False)
source=PKG/'proof/coq/NeonReuse';meta=json.loads((source/'sources.json').read_text());records=[]
for f in source.glob('*.v'):shutil.copy2(f,R/f.name)
shutil.copy2(PKG/'proof/coq/NeonVectorFacts.v',R/'NeonVectorFacts.v')
meta['compile_order'].append('NeonVectorFacts')
flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
for directory,namespace in [('Core','Qu8Rdsum'),('NeonCore','NeonCore'),('Layout','LayoutNeon'),('Rvv','VektoRvv'),('NeonLib','NeonLib')]:flags+=['-Q',str(S/directory),namespace]
flags+=['-Q',str(R),'NeonReuse']
for name in meta['compile_order']:
 f=R/(name+'.v');cmd=[str(REPO/'.local/qcp/env-exec.sh'),*flags,str(f)];start=time.time()
 def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
 def compile_one(_):
  with (R/(name+'.log')).open('w') as log:
   try:return subprocess.run(cmd,cwd=R,stdout=log,stderr=subprocess.STDOUT,timeout=300,preexec_fn=limit).returncode
   except subprocess.TimeoutExpired:return 124
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:rc=list(pool.map(compile_one,[None]))[0]
 records.append(dict(command=cmd,rc=rc,seconds=time.time()-start,source_sha256=hashlib.sha256(f.read_bytes()).hexdigest()))
 (R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,rc=rc,partial=bool(rc),whole_kernel_verified=False,scope='mathematical loop support only',commands=records),indent=2)+'\n')
 print(name,rc,flush=True)
 if rc:raise SystemExit(rc)
