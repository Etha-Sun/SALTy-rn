from pathlib import Path
import subprocess,json,time
w=Path('/tmp/f16-fabs-model-v2-controls');out={}
for name,c in json.loads((w/'commands.json').read_text()).items():
 t=time.time()
 with (w/(name+'.log')).open('w') as log:
  try:
   r=subprocess.run(c,cwd=w,stdout=log,stderr=subprocess.STDOUT,timeout=100);s={'exit':r.returncode}
  except subprocess.TimeoutExpired:s={'timeout':True}
 s['seconds']=time.time()-t;out[name]=s;(w/'results.json').write_text(json.dumps(out,indent=2)+'\n');print(name,s,flush=True)
