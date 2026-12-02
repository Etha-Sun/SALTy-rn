"""Build and run frozen kernels and the signed lowering on real ISA intrinsics."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import resource
import subprocess
import sys
import time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from paths import PKG, REPO

p = argparse.ArgumentParser()
p.add_argument('--jobs', type=int, required=True)
p.add_argument('--run-dir', required=True)
p.add_argument('--signed-input', required=True)
p.add_argument('--counterexample', action='store_true')
a = p.parse_args()
assert a.jobs == 32
R = Path(a.run_dir).resolve()
R.mkdir(parents=True, exist_ok=False)
tools = REPO / 'research/sol-pipeline-comparison-20261030/tools'
signed = Path(a.signed_input).read_bytes()
approval = json.loads((PKG / 'ledger.json').read_text())['compatibility_rewrites'][0]
assert hashlib.sha256(signed).hexdigest() == approval['signed_lowered_sha256']
driver=(PKG/'proof/difftest/kernel_driver.c').read_text()
assert '#include "qcp_neon_ptr_ops.h"' in driver and '#include "compare.inc"' in driver
assert '#include "qcp_floor_u64_host.h"' in driver
assert 'define qcp_floor_u64' not in driver
assert 'rdsum_equal_u32(c,out,want)' in driver
assert 'SEMANTIC_FIXED' not in driver
source_files=[PKG/'proof/lowered/neon/qcp_floor_u64_host.h',PKG/'proof/lowered/neon/qcp_floor_u64.proto.h',PKG/'proof/difftest/kernel_driver.c',PKG/'spec/compare.inc',
              PKG/'impl/qu8-rdsum.A-neon.c',PKG/'impl/qu8-rdsum.Bopt-rvv.c',
              PKG/'proof/lowered/neon/neon.normalized.c',PKG/'proof/lowered/neon/qcp_neon_ptr_ops.h',
              PKG/'proof/lowered/rvv/qu8-rdsum.Bopt-rvv.lowered.c',PKG/'proof/lowered/rvv/qcp_rvv_ptr_ops.h']
source_pins={str(f.relative_to(PKG)):hashlib.sha256(f.read_bytes()).hexdigest() for f in source_files}
records = []
env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(R/'zig-global'), ZIG_LOCAL_CACHE_DIR=str(R/'zig-local'))
def save(rc=3, **kw):
    (R/'status.json').write_text(json.dumps(dict(jobs=a.jobs, rc=rc,
        partial=rc != 0, whole_kernel_verified=False,
        scope='real ISA differential tests; original A, signed lowering, original Bopt',
        commands=records, source_sha256=source_pins, **kw), indent=2)+'\n')
def execute(cmd, log, seconds=300, memory_gib=16):
    def limit():
        resource.setrlimit(resource.RLIMIT_AS, (memory_gib*1024**3, memory_gib*1024**3))
    start=time.time()
    try:
        result=subprocess.run(cmd, cwd=R, env=env, capture_output=True, text=True,
                              timeout=seconds, preexec_fn=limit)
        rc=result.returncode;out=result.stdout+result.stderr
    except subprocess.TimeoutExpired:
        rc=124;out='PROCESS TIMEOUT'
    (R/log).write_text(out)
    return dict(command=cmd,rc=rc,seconds=time.time()-start,log=log,
                timeout_seconds=seconds,address_space_bytes=memory_gib*1024**3)

programs={}
for name in ['neon-original','neon-lowered','neon-signed','rvv-original','rvv-lowered']:
    side=name.split('-')[0];low='original' not in name;d=R/name;d.mkdir()
    if side=='neon' and low:
        raw=signed.decode() if name=='neon-signed' else (PKG/'proof/lowered/neon/neon.normalized.c').read_text()
        (d/'neon-host-kernel.c').write_text(raw[raw.index('void test_neon('):])
    cmd=[str(tools/'ziglang/zig'),'cc','-target',
         'aarch64-linux-musl' if side=='neon' else 'riscv64-linux-musl',
         '-O2','-static','-ffp-contract=off','-DQCP_XC_ALIASCHECK']
    cmd+=['-DNEON'] if side=='neon' else ['-mcpu=generic_rv64+m+a+f+d+c+v']
    if low:cmd+=['-DLOWERED']
    for inc in [REPO/'benchmark/XNNPACK',PKG/'tools/rvv_ptr_lower/stub-include',
                PKG/'impl',PKG/'spec',PKG/'proof/lowered'/side,d]:
        cmd+=['-I'+str(inc)]
    exe=d/'kernel';cmd += [str(PKG/'proof/difftest/kernel_driver.c'),'-o',str(exe)]
    row=execute(cmd,name+'.build.log');records.append(row);save()
    if row['rc']:raise SystemExit(row['rc'])
    programs[name]=exe
tasks=[]
for name,exe in programs.items():
    for vlen in ([128,256,512] if name.startswith('rvv') else [None]):
        label=name+(str(vlen) if vlen else '')
        cmd=[str(tools/('qemu-riscv64-static' if vlen else 'qemu-aarch64-static'))]
        if vlen:cmd+=['-cpu',f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0']
        cmd+=[str(exe)]
        tasks.append((label,cmd,False))
        if a.counterexample:tasks.append((label+'-rows2p31',cmd+['2147483648'],True))
def one(task):
    label,cmd,large=task
    row=execute(cmd,label+'.log',1800,96 if large else 16)
    row.update(label=label,domain='outside C-005' if large else 'inside C-005')
    try:
        data=json.loads((R/row['log']).read_text().strip().splitlines()[-1])
        want=0 if label.startswith('neon') else 1
        row['data']=data
        row['passed']=row['rc']==0 and (not large or data['first']==want)
    except (ValueError,KeyError,IndexError):row['passed']=False
    return row
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
    results=list(pool.map(one,tasks))
records+=results
digests={r['data']['digest'] for r in results if 'data' in r and 'digest' in r['data']}
passed=all(r['passed'] for r in results) and len(digests)==1
save(0 if passed else 1,equal_normal_outputs=len(digests)==1,pass_test=passed,
     signed_patch_sha256=approval['patch_sha256'],compiler_premises=['-ffp-contract=off','QCP_XC_ALIASCHECK'])
print('original/signed real-ISA differential tests',passed,flush=True)
raise SystemExit(0 if passed else 1)
