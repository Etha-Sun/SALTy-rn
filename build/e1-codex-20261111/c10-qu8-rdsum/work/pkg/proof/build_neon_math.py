import argparse,json,hashlib,re,resource,shutil,subprocess,sys,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
P=Path(__file__).resolve().parent;REPO=__import__('paths').REPO;R=Path(a.run_dir).resolve();R.mkdir(parents=True,exist_ok=False)
M=R/'Model';M.mkdir();V=R/'Proof';V.mkdir();records=[]
for name,d in [('Model',M),('Proof',V)]:shutil.copy2(P/f'coq/NeonMath/{name}.v',d/f'{name}.v')
C=R/'math.c';C.write_bytes((P/'c/NeonMath/math.c').read_bytes());src=C.read_text();raw=(P/'lowered/neon/neon.normalized.c').read_text()
for name in ['min','doz']:
 fn=lambda s:re.search(r'static inline size_t '+name+r'\(size_t a, size_t b\)\s*(?:/\*.*?\*/\s*)?\{[^\n]+\}',s,re.S)[0]
 strip=lambda s:re.sub(r'\s+','',re.sub(r'/\*.*?\*/','',s,flags=re.S))
 assert strip(fn(src))==strip(fn(raw)),name
(R/'pins.json').write_text(json.dumps({str(f.relative_to(R)):hashlib.sha256(f.read_bytes()).hexdigest() for f in [C,M/'Model.v',V/'Proof.v']},indent=2)+'\n')
G=R/'Goals';cmd=[sys.executable,str(P/'run_qcp.py'),'--input',str(C),'--run-dir',str(G),'--namespace','NeonMathVC'];x=subprocess.run(cmd,capture_output=True,text=True);records.append(dict(command=cmd,rc=x.returncode,output=x.stdout+x.stderr))
ENV=REPO/'.local/qcp/env-exec.sh';flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(M),'NeonMath','-Q',str(G),'NeonMathVC','-Q',str(V),'NeonMathProof']
rc=x.returncode
if not rc:
 for file in [M/'Model.v',G/'math_goal.v',V/'Proof.v']:
  cmd=[str(ENV),*flags,str(file)];t=time.time()
  def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
  with (R/(file.stem+'.log')).open('w') as log:
   try:rc=subprocess.run(cmd,cwd=R,stdout=log,stderr=subprocess.STDOUT,timeout=120,preexec_fn=limit).returncode
   except subprocess.TimeoutExpired:rc=124
  records.append(dict(command=cmd,rc=rc,seconds=time.time()-t));print(file.name,rc,flush=True)
  if rc:break
if not rc:
 allowed={line.split('#')[0].strip().split()[0] for line in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if line.split('#')[0].strip()};short={s.rsplit('.',1)[-1] for s in allowed};log=(R/'Proof.log').read_text();names=set(re.findall(r'^([A-Za-z_][A-Za-z0-9_.]*)\s*:',log,re.M))-{'Axioms'};bad=sorted(names-allowed-short)
 if 'addr_of_arrow_field_inv' in log:bad.append('FORBIDDEN inverse')
 (R/'assumptions.json').write_text(json.dumps(dict(assumptions=sorted(names),unexpected=bad),indent=2)+'\n');rc=int(bool(bad))
(R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,rc=rc,scope='actual min/doz helper bodies only',whole_kernel_verified=False,partial=bool(rc),commands=records),indent=2)+'\n');raise SystemExit(rc)
