from pathlib import Path
import os,subprocess,json,time
PKG=Path(__file__).resolve().parents[2]; WORK=PKG.parent; REPO=WORK.parents[3]
TOOLS=REPO/'research/sol-pipeline-comparison-20261030/tools'
run=WORK/'runs/difftest-v16';run.mkdir(parents=True,exist_ok=True)
os.environ['ZIG_GLOBAL_CACHE_DIR']=str(run/'zig-global');os.environ['ZIG_LOCAL_CACHE_DIR']=str(run/'zig-local')
# Select the tool-generated function verbatim for the real-ISA host translation unit.
s=(PKG/'proof/lowered/neon/neon.normalized.c').read_text();s=s[s.index('void test_neon('):]
(run/'neon-host-kernel.c').write_text(s)
records=[]
for isa,target,flags in [('neon','aarch64-linux-musl',['-DNEON']),('rvv','riscv64-linux-musl',['-mcpu=generic_rv64+m+a+f+d+c+v'])]:
 for lowered in (False,True):
  name=isa+('-lowered' if lowered else '-original')
  cmd=[str(TOOLS/'ziglang/zig'),'cc','-target',target,'-O2','-static','-ffp-contract=off','-I'+str(REPO/'benchmark/XNNPACK'),'-I'+str(PKG/'tools/rvv_ptr_lower/stub-include'),'-I'+str(PKG/'impl'),'-I'+str(PKG/'proof/lowered'/isa),'-I'+str(run),*flags]
  if lowered:cmd+=['-DLOWERED']
  cmd+=[str(PKG/'proof/difftest/kernel_driver.c'),'-o',str(run/name)]
  t=time.time();r=subprocess.run(cmd,capture_output=True,text=True,timeout=240)
  (run/(name+'.build.log')).write_text(r.stdout+r.stderr)
  records.append(dict(command=cmd,rc=r.returncode,seconds=time.time()-t))
  (run/'build-status.json').write_text(json.dumps(records,indent=2)+'\n')
  print(name,r.returncode,flush=True)
  if r.returncode:raise SystemExit(r.returncode)
