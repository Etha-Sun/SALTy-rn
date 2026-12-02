#!/usr/bin/env python3
"""Native original counter-truncation witness, with a fully initialized table."""
import argparse,subprocess,json,hashlib,os,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
 a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,required=True);a.add_argument('--run-dir',type=Path,required=True);v=a.parse_args()
 if v.jobs!=32:a.error('--jobs must be 32')
 r=v.run_dir.resolve();r.mkdir(parents=True,exist_ok=True)
 if any(r.iterdir()):a.error('run-dir must be empty')
 l=json.loads((P/'ledger.json').read_text());t=Path(l['repo_root'])/'research/sol-pipeline-comparison-20261030/tools';env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(r/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(r/'zig-local'))
 for x,h in l['tool_sha256'].items():assert digest(t/x)==h,x
 s=dict(argv=[*__import__('sys').argv],cwd=os.getcwd(),passed=False,partial=True,proof_complete=False,records=[],original_sha256={str(p.relative_to(P)):digest(p) for p in [P/'impl/f32-argmaxpool.A-neon.c',P/'impl/f32-argmaxpool.Bopt-rvv.c']},K=2147483649,table_bytes=17179869192)
 start=time.monotonic()
 def run(tag,c,expected=None,timeout=180):
  c=['prlimit','--as=34359738368','--core=0','--','timeout','-k','10',str(timeout),*map(str,c)]
  q=subprocess.run(c,cwd=r,env=env,capture_output=True);(r/(tag+'.stdout')).write_bytes(q.stdout);(r/(tag+'.stderr')).write_bytes(q.stderr)
  s['records'].append(dict(label=tag,argv=c,cwd=str(r),rc=q.returncode,stdout_sha256=hashlib.sha256(q.stdout).hexdigest(),stderr_sha256=hashlib.sha256(q.stderr).hexdigest()))
  if q.returncode:raise RuntimeError(tag+': '+str(q.returncode)+': '+q.stderr.decode(errors='replace')[-1000:])
  if expected is not None and q.stdout!=expected:raise RuntimeError(tag+': unexpected output '+repr(q.stdout))
 def build(task):
  side,opt=task;exe=r/(side+'-'+opt+'.elf');target=['-target','aarch64-linux-musl','-DTEST_NEON'] if side=='A' else ['-target','riscv64-linux-musl','-mcpu=baseline_rv64+v']
  run('build-'+side+'-'+opt,[t/'ziglang/zig','cc',*target,'-'+opt,*l['compiler_flags'],'-fno-vectorize','-fno-slp-vectorize',P/'difftest/large_count.c','-o',exe],timeout=900)
  return task,exe
 try:
  with ThreadPoolExecutor(max_workers=32) as ex:binaries=dict(ex.map(build,[(side,opt) for side in ['A','B'] for opt in ['O0','O2']]))
  tasks=[(side,opt,n) for side in ['A','B'] for opt in ['O0','O2'] for n in ([0] if side=='A' else [128,256,512])]
  def replay(task):
   side,opt,n=task;cmd=[t/'qemu-aarch64-static'] if side=='A' else [t/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={n},elen=64,vext_spec=v1.0']
   expected=b'K 2147483649 TABLE 17179869192\n'+(b'4a123456 a5a5a5a5\n' if side=='A' else b'3f800000 00000000\n')+b'FRAME 1\n'
   run('replay-'+side+'-'+opt+'-v'+str(n),[*cmd,binaries[side,opt]],expected,timeout=3600)
   print(side,opt,n,'counterexample reproduced',flush=True)
  with ThreadPoolExecutor(max_workers=32) as ex:list(ex.map(replay,tasks))
  s.update(passed=True,partial=False,scope='original finite-count counterexample only; no repaired-kernel equivalence credit',rc=0)
 except Exception as e:s.update(error=str(e),rc=1)
 finally:s['seconds']=round(time.monotonic()-start,3);(r/'status.json').write_text(json.dumps(s,indent=2)+'\n')
 print(json.dumps({k:s[k] for k in ['passed','rc','seconds']}));raise SystemExit(s['rc'])
if __name__=='__main__':main()
