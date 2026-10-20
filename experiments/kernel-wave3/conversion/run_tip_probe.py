import json,subprocess,os,signal,time
from pathlib import Path
p=Path('/srv/home/yuechunsun/tools/lean/build/shim-c-next/experiments/kernel-wave3/conversion/qu8-f32-vcvt-v1/logs/tip-probe01')
c=json.loads((p/"command.json").read_text())
t=time.monotonic()
with (p/"run.log").open("w") as f:
 x=subprocess.Popen(c,cwd='/srv/home/yuechunsun/tools/lean/build/shim-c-next/experiments/kernel-wave3/conversion/qu8-f32-vcvt-v1/annotated',stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
 try: code=x.wait(timeout=180)
 except subprocess.TimeoutExpired:
  os.killpg(x.pid,signal.SIGTERM);x.wait(timeout=10);code=124
r=json.loads((p/"raw.json").read_text()) if (p/"raw.json").exists() else []
y={"exit":code,"elapsed":time.monotonic()-t,"total":len(r),"passed":sum(bool(g["passed"]) for g in r),"scope":"Diagnostic strategy-only comparison, not closure evidence."}
(p/"result.json").write_text(json.dumps(y,indent=2)+"\n")
print(y)
