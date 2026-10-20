import subprocess,json,time
from pathlib import Path
w=Path('/tmp/f16-round-native-instance');commands=json.loads((w/'commands.json').read_text());results={};start=time.time()
for name,cmd in commands.items():
 t=time.time()
 with (w/(name+'.log')).open('w') as o:
  try:
   p=subprocess.run(cmd,cwd=w/'annotated',stdout=o,stderr=subprocess.STDOUT,timeout=min(180,600-(time.time()-start)));status={'exit':p.returncode}
  except subprocess.TimeoutExpired:status={'timeout':True}
 status['seconds']=time.time()-t;results[name]=status
 (w/'results.json').write_text(json.dumps(results,indent=2)+'\n')
 print(name,status,flush=True)
 if status.get('timeout'):break
