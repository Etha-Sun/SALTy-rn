#!/usr/bin/env python3
"""Refresh development pins after reviewed edits; the replay never invokes this file."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
PKG=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);a=p.parse_args();repo=a.repo.resolve()
ledger=PKG/'ledger.json';d=json.loads(ledger.read_text())
for name,h in d['frozen_sources_sha256'].items():assert sha(PKG/name)==h,'frozen source changed: '+name
for name,h in d['tool_vendor_sha256'].items():
    if '__pycache__' not in name:assert sha(PKG/name)==h,'vendored rule source changed: '+name
for root in [PKG/'tools-vendor']:
    for cache in root.rglob('__pycache__'):shutil.rmtree(cache)
assert not (PKG/'.lia.cache').exists() and not (PKG/'.nia.cache').exists(), 'runtime arithmetic caches belong in run-dir'
def tree(root):return {str(f.relative_to(PKG)):sha(f) for f in sorted(root.rglob('*')) if f.is_file()}
d['tool_vendor_sha256']=tree(PKG/'tools-vendor');d['library_files_sha256']=tree(PKG/'contracts')
d['package_sha256']={str(f.relative_to(PKG)):sha(f) for f in sorted(PKG.rglob('*'))
    if f.is_file() and f!=ledger and not any(part in ('contracts','tools-vendor','impl','__pycache__') for part in f.relative_to(PKG).parts)}
isa='research/sol-pipeline-comparison-20261030/tools/'
hints=['.local/qcp/env-exec.sh','.local/qcp/runtime/coq-flags.json','.local/qcp/runtime/bin/qcp-env',
       '.local/qcp/runtime/bin/qcp','.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck',
       '.local/qcp/coq-8.20.1/bin/coqc',isa+'ziglang/zig',isa+'qemu-aarch64-static',isa+'qemu-riscv64-static',
       isa+'ziglang/lib/include/arm_neon.h',isa+'ziglang/lib/include/riscv_vector.h']
d['external_tool_sha256']={h:sha(repo/h) for h in hints}
for exe in ['gcc','timeout','prlimit']:
    path=Path(shutil.which(exe)).absolute();d['external_tool_sha256'][str(path)]=sha(path)
d['external_tool_sha256'][str(Path(sys.executable).absolute())]=sha(sys.executable)
d['whole_kernel_verified']=False
d['floating_environment']={'neon':'AArch64 FPCR=0 (RN, FZ=DN=AH=0)','rvv':'RV64 V1.0, frm=RNE, vstart=0, VLEN=128/256/512','observation':'exact active output values; floating flags and traps excluded'}
ledger.write_text(json.dumps(d,indent=2)+'\n')
print('pins refreshed; no proof or acceptance result is changed')
