#!/usr/bin/env python3
"""Read-only contract coverage inventory, not a QCP verification gate.

Exit 3 means the required library is incomplete. JSON goes to stdout.
Only named bodyless pointer-form declarations are counted as coverage.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

WORK = Path(__file__).resolve().parents[1]
REPO = Path('/srv/home/yuechunsun/tools/lean')
LIB = REPO / 'build/e2e3-workers-20261106/intrinsics-v1.6'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def uncomment(s):
    return re.sub(r'/\*.*?\*/|//[^\n]*', ' ', s, flags=re.S)


expected_manifest = 'c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f'
assert sha(LIB / 'SHA256SUMS') == expected_manifest, 'v1.6 manifest identity mismatch'
manifest = {}
for line in (LIB / 'SHA256SUMS').read_text().splitlines():
    digest, name = line.split(maxsplit=1)
    manifest[name.removeprefix('./')] = digest

sources = {}
rows = []
headers = {}
for isa, suffix in [('neon', 'A-neon'), ('rvv', 'Bopt-rvv')]:
    source = WORK / f'impl/qu8-vadd-minmax.{suffix}.c'
    code = uncomment(source.read_text())
    pattern = r'\b(v\w+)\s*\(' if isa == 'neon' else r'\b(__riscv_\w+)\s*\('
    names = sorted(set(re.findall(pattern, code)))
    sources[str(source.relative_to(WORK))] = sha(source)
    paths = [LIB / 'neon/neon_contracts.h'] if isa == 'neon' else [
        LIB / f'rvv/rvv_contracts_vlen{vlen}.h' for vlen in (128, 256, 512)]
    declarations = {}
    for path in paths:
        rel = str(path.relative_to(LIB))
        digest = sha(path)
        headers[rel] = {'sha256': digest, 'matches_manifest': manifest.get(rel) == digest}
        declarations[rel] = set(re.findall(
            r'^\s*(?:void|size_t)\s+(\w+)\s*\(', path.read_text(), re.M))
    for name in names:
        contract = ('qcpo_' + name) if isa == 'neon' else (
            name if name.startswith('__riscv_vsetvl') else
            'qcp_p_' + name.removeprefix('__riscv_'))
        rows.append({'isa': isa, 'intrinsic': name, 'contract_name': contract,
                     'source_lines': [i for i, line in enumerate(source.read_text().splitlines(), 1)
                                      if re.search(r'\b' + re.escape(name) + r'\s*\(', line)],
                     'headers': {rel: contract in decls for rel, decls in declarations.items()}})

missing = [row for row in rows if not all(row['headers'].values())]
integrity = all(row['matches_manifest'] for row in headers.values())
rc = 3 if missing or not integrity else 0
print(json.dumps({'kind': 'contract-coverage-preflight-only', 'partial': True,
                  'kernel_proved': False, 'rc': rc, 'argv': [sys.executable] + sys.argv,
                  'cwd': str(Path.cwd()), 'library': str(LIB),
                  'manifest_sha256': sha(LIB / 'SHA256SUMS'), 'sources': sources,
                  'headers': headers, 'required_count': len(rows),
                  'missing_count': len(missing), 'requirements': rows}, indent=2))
sys.exit(rc)
