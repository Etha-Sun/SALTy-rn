#!/usr/bin/env python3
"""Check actual AArch64/RVV C ABI facts used as explicit QCP witness premises."""
import argparse,pathlib,json,re,subprocess,time,os,concurrent.futures
p=argparse.ArgumentParser();p.add_argument('--cex',required=True);p.add_argument('--run-dir',required=True);p.add_argument('--jobs',type=int,default=32);a=p.parse_args();assert a.jobs==32
P=pathlib.Path(__file__).resolve().parents[1];out=pathlib.Path(a.run_dir).resolve();out.mkdir(parents=True,exist_ok=True);assert not any(out.iterdir())
source=(P/'cex/harness.c').read_text()
decl=re.search(r'struct xnn_f32_minmax_params\s*\{\s*struct\s*\{[^{}]+\}\s*scalar\s*;\s*\};',source).group()
c=out/'field-layout.c';c.write_text('#include <stddef.h>\n'+decl+'\n'+'''_Static_assert(sizeof(void*)==8,"64-bit pointer ABI");
_Static_assert(sizeof(float)==4,"binary32 storage ABI");
_Static_assert(offsetof(struct xnn_f32_minmax_params,scalar.min)==0,"min offset");
_Static_assert(offsetof(struct xnn_f32_minmax_params,scalar.max)==4,"max offset");
_Static_assert(sizeof(struct xnn_f32_minmax_params)==8,"parameter size");
''')
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(out/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(out/'zig-local'))
commands=json.loads((pathlib.Path(a.cex)/'status.json').read_text())['commands'];targets={}
for record in commands:
 cmd=record['argv']
 if '-target'in cmd:targets.setdefault(cmd[cmd.index('-target')+1],cmd)
assert set(targets)=={'aarch64-linux-musl','riscv64-linux-musl'}
records=[]
def go(item):
 target,original=item;cmd=list(original);idx=cmd.index('-o');cmd[idx+1]=str(out/(target+'.o'))
 source_indices=[i for i,v in enumerate(cmd)if v.endswith('/cex/harness.c')];assert len(source_indices)==1
 cmd[source_indices[0]]=str(c);cmd.append('-c');cmd=['prlimit','--as=17179869184','timeout','120']+cmd
 t=time.time();q=subprocess.run(cmd,capture_output=True,env=env,timeout=140)
 (out/(target+'.log')).write_bytes(q.stdout+q.stderr);records.append(dict(target=target,argv=cmd,rc=q.returncode,seconds=time.time()-t));return q.returncode==0
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs)as pool:passed=all(pool.map(go,targets.items()))
(out/'status.json').write_text(json.dumps(dict(passed=passed,jobs=a.jobs,records=records,facts={'pointer_bytes':8,'float_bytes':4,'scalar.min_offset':0,'scalar.max_offset':4,'params_bytes':8},scope='C ABI validation; Coq frontend representation equalities remain explicit witness arguments'),indent=2)+'\n')
print('C ABI layout',passed,flush=True);raise SystemExit(0 if passed else 1)
