from pathlib import Path
import subprocess,json,time
w=Path(__file__).resolve().parent
results={}
overall_start=time.time()
for name,cmd in json.loads((w/'closure-commands.json').read_text()).items():
 start=time.time()
 with (w/(name+'.log')).open('w') as log:
  try:
   p=subprocess.run(cmd,cwd=w/'annotated',stdout=log,stderr=subprocess.STDOUT,timeout=max(1,min(180,180-(time.time()-overall_start))));r={'exit':p.returncode}
  except subprocess.TimeoutExpired:r={'timeout':True}
 r['seconds']=time.time()-start;results[name]=r;(w/'closure-results.json').write_text(json.dumps(results,indent=2)+'\n');print(name,r,flush=True)
