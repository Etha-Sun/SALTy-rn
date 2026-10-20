import subprocess,json,time
from pathlib import Path
c=json.loads(Path("/tmp/f16-round-native-candidate/command14.json").read_text());t=time.time()
with open("/tmp/f16-round-native-candidate/run14.log","w") as o:
 try:
  r=subprocess.run(c,stdout=o,stderr=subprocess.STDOUT,timeout=150);result={"exit":r.returncode}
 except subprocess.TimeoutExpired:result={"timeout":True}
result["seconds"]=time.time()-t
Path("/tmp/f16-round-native-candidate/result14.json").write_text(json.dumps(result,indent=2)+"\n");print(result)
