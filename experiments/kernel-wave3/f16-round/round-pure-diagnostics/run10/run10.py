import subprocess,json,time
from pathlib import Path
c=json.loads(Path("command10.json").read_text())
t=time.time()
with open("run10.log","w") as out:
 try:
  r=subprocess.run(c,stdout=out,stderr=subprocess.STDOUT,timeout=160); status={"returncode":r.returncode}
 except subprocess.TimeoutExpired:
  status={"timeout":True}
status["seconds"]=time.time()-t
Path("result10.json").write_text(json.dumps(status,indent=2)+"\n")
print(json.dumps(status))
