#!/usr/bin/env python3
"""Prepare a reviewable source manifest; verification never updates this manifest."""
import argparse,hashlib,json,shutil,sys
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);a=p.parse_args()
PKG=Path(__file__).resolve().parents[1];ROOT=a.repo.resolve();LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.7.4'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
 b=p.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
origins={'impl/f32-vcmul.A-neon.c':'d52d5ae144d95685d08cc9bee74c0d06354e80be',
         'impl/f32-vcmul.Bopt-rvv.c':'3b7118598291501375734148ab1c83aef57b6d23',
         'impl/f32-vcmul.harness.c':'d1032d424450d29955047110f43c87044453fb09'}
assert all(blob(PKG/f)==h for f,h in origins.items())
external=['.local/qcp/env-exec.sh','.local/qcp/runtime/coq-flags.json',
 '.local/qcp/coq-8.20.1/bin/coqc','.local/qcp/QCP-V2.1.4/linux-binary/symexec',
 '.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck',
 '.local/qcp/runtime/bin/qcp','.local/qcp/runtime/bin/qcp-env',
 'research/sol-pipeline-comparison-20261030/tools/ziglang/lib/include/arm_neon.h',
 'research/sol-pipeline-comparison-20261030/tools/ziglang/lib/include/riscv_vector.h',
 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig',
 'research/sol-pipeline-comparison-20261030/tools/qemu-aarch64-static',
 'research/sol-pipeline-comparison-20261030/tools/qemu-riscv64-static',
 'research/sol-pipeline-comparison-20261030/tools/qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',
 'research/sol-pipeline-comparison-20261030/tools/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64',
 'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt']
files=sorted(p for p in PKG.rglob('*')if p.is_file()and p.name!='ledger.json')
assert not any(p.is_symlink()or '__pycache__'in p.parts or p.suffix in ['.vo','.vos','.vok','.pyc']for p in files)
ledger=dict(kernel='f32-vcmul',artifact_kind='fresh-replay-source-package',library='intrinsics-v1.7.4',
 source_git_blobs=origins,frozen_sources_sha256={f:sha(PKG/f)for f in origins},
 library_sha256={f:sha(LIB/f)for f in ['MANIFEST-v174.json','SHA256SUMS-v174']},
 dependency_sha256={f:sha(ROOT/f)for f in external},
 system_tools_sha256={n:sha(Path(shutil.which(n)).resolve())for n in ['python3','gcc','timeout','prlimit']},
 tool_sha256={str(p.relative_to(PKG)):sha(p)for p in (PKG/'tools-vendor').rglob('*')if p.is_file()},
 package_sha256={str(p.relative_to(PKG)):sha(p)for p in files},
 compile_flags=['-O2','-ffp-contract=off','-fno-fast-math'],
 conditions=['VEKTO-C-018','VEKTO-C-017b'],profiles=[128,256,512],
 observation='Exact common component lists on C-017b; executable comparator uses numeric-or-both-NaN.',
 primary_original_result='Bitwise inequivalence from NaN payload propagation; rerun original C/QEMU evidence.',
 trust_boundary='C-shim partial correctness under pinned intrinsic contracts; not compiler/ISA end-to-end correctness or termination.')
ledger['regression_stdout_sha256']=json.loads((PKG/'spec/regression-digests.json').read_text())['stdout_sha256']
(PKG/'ledger.json').write_text(json.dumps(ledger,indent=2)+'\n')
print('sealed',len(files),'package files')
