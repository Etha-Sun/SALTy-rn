import subprocess,json,time
from pathlib import Path
w=Path("/tmp/f16-round-native-baseline");t=time.time()
with (w/"helpers.log").open("w") as o:
 try:
  r=subprocess.run(json.loads((w/"command.json").read_text()),cwd=w/"annotated",stdout=o,stderr=subprocess.STDOUT,timeout=150);result={"exit":r.returncode}
 except subprocess.TimeoutExpired:result={"timeout":True}
result["seconds"]=time.time()-t
(w/"results.json").write_text(json.dumps(result,indent=2)+"\n");print(result)
