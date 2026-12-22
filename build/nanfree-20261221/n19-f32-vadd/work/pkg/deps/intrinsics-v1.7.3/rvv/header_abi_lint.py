#!/usr/bin/env python3
"""Reject QCP's 32-bit plain long in contract/type headers; long long is explicit 64-bit.
Scan the current RVV headers and read-only v1.6 NEON/x86/HVX/common headers.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

RELEASE = Path('/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.6')


def bare_long_lines(text):
    # Keep line numbers, but ignore comments and string/character literals.
    text = re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
                  lambda m: '\n' * m[0].count('\n') + ' ', text, flags=re.S)
    tokens = list(re.finditer(r'\b[A-Za-z_]\w*\b|\S', text))
    bad = []
    i = 0
    while i < len(tokens):
        if tokens[i][0] == 'long':
            if i + 1 < len(tokens) and tokens[i+1][0] == 'long':
                i += 2
                continue
            bad.append(text.count('\n', 0, tokens[i].start()) + 1)
        i += 1
    return bad


def main():
    current = Path(sys.argv[1])
    groups = {'rvv': sorted(current.glob('rvv_contracts_vlen*.h'))}
    groups.update({isa: sorted((RELEASE / isa).rglob('*.h')) for isa in ('neon', 'x86', 'hvx', 'common')})
    errors = []
    records = {}
    for isa, files in groups.items():
        if not files:
            errors.append('no headers found: ' + isa)
        for p in files:
            data = p.read_bytes()
            hits = bare_long_lines(data.decode())
            records[str(p)] = dict(isa=isa, sha256=hashlib.sha256(data).hexdigest(), bare_long_lines=hits)
            if hits:
                errors.append(str(p) + ': ' + str(hits))
    controls = {s: bool(bare_long_lines(s)) == expected for s, expected in [
        ('void f(long stride);', True), ('typedef unsigned long size_t;', True),
        ('void f(long long stride);', False), ('typedef unsigned long long size_t;', False),
        ('long /* comment */ long x;', False), ('/* long */ int x;', False)]}
    if not all(controls.values()):
        errors.append('lint positive/negative control failed')
    print(json.dumps(dict(headers=records, counts={k: len(v) for k,v in groups.items()}, controls=controls, errors=errors)))
    return bool(errors)


if __name__ == '__main__':
    sys.exit(main())
