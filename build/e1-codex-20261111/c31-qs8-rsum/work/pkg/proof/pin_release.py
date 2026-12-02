#!/usr/bin/env python3
"""Seal exact package inputs after all source development has finished."""
import hashlib,json,shutil,sys
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ledger=json.loads((P/'ledger.json').read_text())
external=['build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt','.local/qcp/runtime/bin/qcp','.local/qcp/env-exec.sh','.local/qcp/runtime/bin/qcp-env','.local/qcp/runtime/coq-flags.json','.local/qcp/coq-8.20.1/bin/coqc','.local/qcp/QCP-V2.1.4/linux-binary/symexec','.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck']
t='research/sol-pipeline-comparison-20261030/tools/'
external += [t+'ziglang/lib/include/'+n for n in ['arm_neon.h','riscv_vector.h','stdint.h','stddef.h']]
external += [t+s for s in ['ziglang/zig','qemu-aarch64-static','qemu-riscv64-static','qemu-11.1.3-dl/x/usr/bin/qemu-riscv64']]
# Pin all shared-library inputs listed by the authoritative release checksum file.
lib=R/ledger['library'];checks=(lib/'SHA256SUMS-v174').read_text().splitlines()
for line in checks:
 parts=line.split(maxsplit=1)
 if len(parts)==2:
  name=parts[1].lstrip('*');p=lib/name
  assert p.is_file() and h(p)==parts[0],name
  external.append(str(p.relative_to(R)))
ledger['external_sha256']={n:h(R/n)for n in external}
ledger['host_tools_sha256']={n:h(Path(shutil.which(n)).resolve())for n in ['gcc','python3','timeout','prlimit']}
ledger['package_sha256']={str(p.relative_to(P)):h(p)for p in sorted(P.rglob('*'))if p.is_file()and p.name!='ledger.json'and not any(x=='__pycache__'for x in p.parts)and p.suffix not in ['.vo','.vos','.vok','.glob','.log']and not p.name.startswith('.')}
for k in ['partial','whole_kernel_verified','development_status']:ledger.pop(k,None)
ledger['verification_evidence']='The full check.py run status determines verification; input hashes alone are not proof.'
ledger['release_ready']=True
(P/'ledger.json').write_text(json.dumps(ledger,indent=2)+'\n')
