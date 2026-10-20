from pathlib import Path
import subprocess,json,time
w=Path(__file__).resolve().parent
results={}
for name,cmd in json.loads((w/'smt-commands.json').read_text()).items():
 start=time.time()
 with (w/(name+'.log')).open('w') as log:
  try:
   p=subprocess.run(cmd,cwd=w/'annotated',stdout=log,stderr=subprocess.STDOUT,timeout=180);r={'exit':p.returncode}
  except subprocess.TimeoutExpired:r={'timeout':True}
 r['seconds']=time.time()-start;results[name]=r;(w/'smt-results.json').write_text(json.dumps(results,indent=2)+'\n');print(name,r,flush=True)
