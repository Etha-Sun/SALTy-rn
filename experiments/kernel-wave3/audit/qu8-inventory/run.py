from pathlib import Path
import json,subprocess,time
p=Path(__file__).resolve().parent
c=json.loads((p/"command.json").read_text())
t=time.monotonic()
with (p/"generation.log").open("w") as f:
 try:r=subprocess.run(c,cwd=p,stdout=f,stderr=subprocess.STDOUT,timeout=180);code=r.returncode
 except subprocess.TimeoutExpired:code=124
(p/"exit.json").write_text(json.dumps({"exit":code,"seconds":time.monotonic()-t,"scope":"Generation-only diagnostic, simplification disabled; never proof evidence."})+"\n")
print(code)
