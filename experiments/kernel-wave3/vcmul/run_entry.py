from pathlib import Path
import json,subprocess,time
here=Path(__file__).resolve().parent
c=json.loads((here/"entry01-command.json").read_text())
t=time.monotonic()
with (here/"entry01.log").open("w") as f:
 try:r=subprocess.run(c,cwd=here/".build/seed01/annotated",stdout=f,stderr=subprocess.STDOUT,timeout=360);code=r.returncode
 except subprocess.TimeoutExpired:code=124
(here/"entry01-exit.json").write_text(json.dumps({"exit":code,"seconds":time.monotonic()-t})+"\n")
print(code)
