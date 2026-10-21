"""No-SMT preview of exact store proof-strategy matches; not a proof result."""
from pathlib import Path
import hashlib,json,shutil,subprocess,time
HERE=Path(__file__).resolve().parent;SOURCE=HERE/'case/.build/prepare01/annotated';OUT=HERE/'previews/preview01';OUT.mkdir(parents=True,exist_ok=False)
copy=OUT/'annotated';shutil.copytree(SOURCE,copy)
p=copy/'harness.c';p.write_text(p.read_text().replace('\\prover("cvc5",30),\\prover("z3",30)','\\prover(1)'))
command=json.loads((HERE.parent/'typed-stride-pilot-v01/checks/callee01/command.json').read_text())['command']
def setarg(k,v):
 if k in command:command[command.index(k)+1]=str(v)
 else:command[-1:-1]=[k,str(v)]
setarg('-wp-prover','tip');setarg('-wp-fct','__riscv_vsse32_v_u32m8');setarg('-wp-prop','@invariant,@assigns');setarg('-wp-report-json',OUT/'raw.json');setarg('-wp-session',OUT/'session');setarg('-wp-out',OUT/'wp');setarg('-wp-debug',1);setarg('-wp-msg-key','strategy');command[-1]=str(copy/'unit.c')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();pins={str(p):sha(p) for p in copy.iterdir() if p.is_file()};pins[str(Path(__file__))]=sha(Path(__file__))
(OUT/'command.json').write_text(json.dumps({'command':command,'cwd':str(copy),'inputs':pins,'scope':'No external SMT leafs'},indent=2)+'\n')
start=time.monotonic()
with (OUT/'run.log').open('w') as log:r=subprocess.run(command,cwd=copy,stdout=log,stderr=subprocess.STDOUT,timeout=90)
raw=json.loads((OUT/'raw.json').read_text()) if (OUT/'raw.json').exists() else []
result={'exit':r.returncode,'seconds':round(time.monotonic()-start,3),'goals':raw,'inputs_unchanged':all(sha(k)==v for k,v in pins.items()),'scope':'Strategy-matching preview only; no external prover, no completed body claim.'};(OUT/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
