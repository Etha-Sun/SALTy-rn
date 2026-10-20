from pathlib import Path
import subprocess,json,time
w=Path(__file__).resolve().parent
results={}
for name,command in json.loads((w/'relation-commands.json').read_text()).items():
 start=time.time()
 with (w/(name+'.log')).open('w') as log:
  try:
   p=subprocess.run(command,cwd=w/'annotated',stdout=log,stderr=subprocess.STDOUT,timeout=600);item={'exit':p.returncode}
  except subprocess.TimeoutExpired:item={'timeout':True}
 item['seconds']=time.time()-start;results[name]=item;(w/'relation-results.json').write_text(json.dumps(results,indent=2)+'\n');print(name,item,flush=True)
