#!/usr/bin/env python3
"""Prepare a reviewable source manifest; verification never updates this manifest."""
import argparse,hashlib,json,shutil,sys
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--arm-root',type=Path,default=Path('/scratch/meridian/88/tools/armtools'));p.add_argument('--qemu72-dir',type=Path,default=Path('/scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/qemu-7.2'));a=p.parse_args()
PKG=Path(__file__).resolve().parents[1];ROOT=a.repo.resolve();LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.7.4'
ARM=a.arm_root.resolve();Q72=a.qemu72_dir.resolve()
# Hashes that must be identical to the original (pre-relocation) ledger; env-exec.sh, coq-flags.json, qcp-env and the system tools may change on a13.
MUST_MATCH={'.local/qcp/coq-8.20.1/bin/coqc': 'f42930059b9da09d3432fe3b164490943cf67483421b131fa8596ec8c1cae3fa', '.local/qcp/QCP-V2.1.4/linux-binary/symexec': '0e74c446cebca8c804ff9b838f07c67f23e31a093630675bc720b25c986e1032', '.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck': '1020125321f58191a8e0769d04bd9de46bb36237f6f9807cde62157a344c965d', '.local/qcp/runtime/bin/qcp': '0e74c446cebca8c804ff9b838f07c67f23e31a093630675bc720b25c986e1032', 'research/sol-pipeline-comparison-20261030/tools/ziglang/lib/include/arm_neon.h': 'dd8ec7811a72c76bd8737f710e9044e7705a62d78f187aa298f24cbf46e6495a', 'research/sol-pipeline-comparison-20261030/tools/ziglang/lib/include/riscv_vector.h': '0a54aad497015bba2e641866704b7bbc9463592501b79db1ddc64b4c9f460d18', 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig': '2858dc89dbbfdd08cceda1b841e7fd0a793a1a67b49f150bc3d0d1de44ed7f51', 'research/sol-pipeline-comparison-20261030/tools/qemu-aarch64-static': 'dce64b2dc6b005485c7aa735a7ea39cb0006bf7e5badc28b324b2cd0c73d883f', 'research/sol-pipeline-comparison-20261030/tools/qemu-riscv64-static': '3d25c6ec0523cf36e51ccd32ecefebed1752958ef384d10ba84c059ac26a4b3c', 'research/sol-pipeline-comparison-20261030/tools/qemu-11.1.3-dl/x/usr/bin/qemu-aarch64': '52a2c32043feea7aab68c2e25f4b546db75202df6dae4659ecd871460b11c4ae', 'research/sol-pipeline-comparison-20261030/tools/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64': '19bbc2e02523dfe77e1468268148e2926255634ce9eb12d751dbbbbdc6e6fdbe', 'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt': 'c68d3f71f5161b757ad0074cf124238ea5ee5f69bfc86fa836cf46e6582eaedc'}
def locate(rel):
 pre='research/sol-pipeline-comparison-20261030/tools/'
 if rel.startswith(pre):
  r=rel[len(pre):]
  return (Q72 if r.endswith('-static') else ARM)/r
 return ROOT/rel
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
 dependency_sha256={f:sha(locate(f))for f in external},
 system_tools_sha256={n:sha(Path(shutil.which(n)).resolve())for n in ['python3','gcc','timeout','prlimit']},
 tool_sha256={str(p.relative_to(PKG)):sha(p)for p in (PKG/'tools-vendor').rglob('*')if p.is_file()},
 package_sha256={str(p.relative_to(PKG)):sha(p)for p in files},
 compile_flags=['-O2','-ffp-contract=off','-fno-fast-math'],
 conditions=['VEKTO-C-018'],profiles=[128,256,512],
 observation='NEON output lanes are bit-identical or both-NaN (nan_eqv) to the exact RVV lane values, for arbitrary inputs including NaN/Inf; outputs_related is numeric equality or both NaN (unchanged); executable comparator uses numeric-or-both-NaN.',
 primary_original_result='Bitwise inequivalence from NaN payload propagation (both sides NaN, payload differs); rerun original C/QEMU evidence. No NaN-freedom condition (C-017b removed).',
 trust_boundary='C-shim partial correctness under pinned intrinsic contracts; not compiler/ISA end-to-end correctness or termination.')
for _k,_v in MUST_MATCH.items():assert ledger['dependency_sha256'][_k]==_v,('hash differs from the original ledger',_k)
ledger['regression_stdout_sha256']=json.loads((PKG/'spec/regression-digests.json').read_text())['stdout_sha256']
(PKG/'ledger.json').write_text(json.dumps(ledger,indent=2)+'\n')
print('sealed',len(files),'package files')
