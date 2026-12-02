import argparse,concurrent.futures,json,resource,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=32);p.add_argument('--rows',type=int);p.add_argument('--label',required=True);a=p.parse_args()
assert a.jobs==32
PKG=Path(__file__).resolve().parents[2];WORK=PKG.parent;REPO=WORK.parents[3]
TOOLS=REPO/'research/sol-pipeline-comparison-20261030/tools';BUILD=WORK/'runs/difftest-v16';OUT=WORK/'runs'/a.label;OUT.mkdir(parents=True,exist_ok=False)
commands=[]
for side in ('neon','rvv'):
 for low in (False,True):
  for vlen in ((None,) if side=='neon' else (128,256,512)):
   name=side+('-lowered' if low else '-original')
   cmd=[str(TOOLS/('qemu-aarch64-static' if side=='neon' else 'qemu-riscv64-static'))]
   if vlen: cmd+=['-cpu',f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0']
   cmd+=[str(BUILD/name)]
   if a.rows:cmd+=[str(a.rows)]
   commands.append((name+(f'-{vlen}' if vlen else ''),cmd))
def one(item):
 name,cmd=item;t=time.time()
 def limit():
  n=(96 if a.rows else 16)*1024**3;resource.setrlimit(resource.RLIMIT_AS,(n,n))
 try:
  r=subprocess.run(cmd,capture_output=True,text=True,timeout=1800,preexec_fn=limit)
  rc=r.returncode;out=r.stdout;err=r.stderr
 except subprocess.TimeoutExpired as e:
  rc=124;out=(e.stdout or b'').decode() if isinstance(e.stdout,bytes) else (e.stdout or '');err='TIMEOUT'
 (OUT/(name+'.log')).write_text(out+err)
 try: data=json.loads(out.strip().splitlines()[-1])
 except Exception:data=None
 good=rc==0 and data is not None
 if good and a.rows:
  want=0 if a.rows>=2**31 and name.startswith('neon') else 1
  good=data['first']==want
 return dict(name=name,command=cmd,rc=rc,seconds=round(time.time()-t,3),data=data,expected_behavior=good)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
 records=list(ex.map(one,commands))
good=all(r['expected_behavior'] for r in records)
if not a.rows:
 digests={r['data']['digest'] for r in records if r['data']};good=good and len(digests)==1
status=dict(jobs=a.jobs,kind='actual-kernel-differential-test; not formal proof',pass_test=good,commands=records)
(OUT/'status.json').write_text(json.dumps(status,indent=2)+'\n')
for r in records:print(r['name'],r['rc'],r['seconds'],r['data'],flush=True)
raise SystemExit(0 if good else 1)
