from pathlib import Path
import json,subprocess,time
p=Path(__file__).resolve().parent
c=json.loads((p/"command01.json").read_text())
t=time.monotonic()
with (p/"run01.log").open("w") as f:
 try:r=subprocess.run(c,cwd=p,stdout=f,stderr=subprocess.STDOUT,timeout=180);code=r.returncode
 except subprocess.TimeoutExpired:code=124
(p/"exit01.json").write_text(json.dumps({"exit":code,"seconds":time.monotonic()-t})+"\n")
print(code)
