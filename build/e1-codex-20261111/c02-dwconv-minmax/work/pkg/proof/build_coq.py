#!/usr/bin/env python3
"""Diagnostic fresh Coq rebuild with dependency ordering, 32 workers, finite limits."""
import concurrent.futures,json,pathlib,re,shutil,subprocess,sys,time
P=pathlib.Path(__file__).resolve().parents[1];R=P.parents[4]
run=pathlib.Path(sys.argv[1]).resolve();run.mkdir(parents=True,exist_ok=True)
if any(run.iterdir()):raise SystemExit('empty run-dir required')
lib=R/'build/e2e3-workers-20261106/intrinsics-v1.1';flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
for ns in ['Dwconv','NeonLib','VektoRvv']:(run/ns).mkdir()
for p in (P/'proof/coq').glob('*.v'):shutil.copyfile(p,run/'Dwconv'/p.name)
shutil.copyfile(lib/'neon/NeonLib.v',run/'NeonLib/NeonLib.v');shutil.copyfile(lib/'neon/NeonLibFacts.v',run/'NeonLib/NeonLibFacts.v');shutil.copyfile(lib/'rvv/RvvModel.v',run/'VektoRvv/RvvModel.v')
extra=sum((['-Q',str(run/ns),ns] for ns in ['Dwconv','NeonLib','VektoRvv']),[])
files={p.stem:p for p in run.rglob('*.v')};done=set();records=[]
def go(name):
 cmd=['prlimit','--as=17179869184','timeout','1800',str(R/'.local/qcp/env-exec.sh'),'coqc',*flags,*extra,str(files[name])]
 t=time.time();p=subprocess.run(cmd,capture_output=True);(run/(name+'.log')).write_bytes(p.stdout+p.stderr)
 records.append(dict(name=name,argv=cmd,rc=p.returncode,seconds=time.time()-t));print(name,p.returncode,flush=True)
 return p.returncode
while len(done)<len(files):
 ready=[]
 for name,p in files.items():
  if name in done:continue
  deps=[]
  for match in re.finditer(r'From (?:Dwconv|NeonLib|VektoRvv) Require (?:Import|Export) ([\w\s]+)\.',p.read_text()):deps+=match.group(1).split()
  for match in re.finditer(r'Require (?:Import|Export) ((?:(?:Dwconv|NeonLib|VektoRvv)\.\w+\s*)+)\.',p.read_text()):deps += [x.split('.')[-1] for x in match.group(1).split()]
  if all(dep in done for dep in deps):ready.append(name)
 if not ready:raise RuntimeError('dependency cycle')
 with concurrent.futures.ThreadPoolExecutor(max_workers=32) as pool:rcs=list(pool.map(go,ready))
 (run/'commands.json').write_text(json.dumps(records,indent=2)+'\n')
 if any(rcs):raise SystemExit(1)
 done.update(ready)
