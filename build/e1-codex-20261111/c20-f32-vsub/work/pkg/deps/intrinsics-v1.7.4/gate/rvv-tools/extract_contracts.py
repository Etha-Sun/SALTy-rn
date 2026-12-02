#!/usr/bin/env python3
"""Extract every contracted function (signature + /*@ ... */ contract) from the RVV / HVX contract files
of the 16 approved packages (read-only).  Output: logs/contracts_raw.json
"""
import hashlib, json, os, re, sys

B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'logs', 'contracts_raw.json')

# (isa, package, root, [files relative to root]) -- the contract files (curated from logs/files.txt)
SRC = [
    ('rvv', 'W04', 'w04-e3-s8rmax/work/pkg-v3', ['shim/rvv/templates/fn_copy.in', 'shim/rvv/templates/fn_qcp_assert.in',
        'shim/rvv/templates/fn_vle8m1.in', 'shim/rvv/templates/fn_vle8m8.in', 'shim/rvv/templates/fn_vmax.in',
        'shim/rvv/templates/fn_vmvxs.in', 'shim/rvv/templates/fn_vredmax.in', 'shim/rvv/templates/fn_vsetvl.in']),
    ('rvv', 'W06', 'w06-e2-x8lut/work/pkg-v3', ['contracts/rvv.h']),
    ('hvx', 'W06', 'w06-e2-x8lut/work/pkg-v3', ['contracts/hvx.h']),
    ('rvv', 'W07', 'w07-e2-qs8vprelu/work/pkg-v3', ['contracts/rvv/rvv_contracts.h.in']),
    ('rvv', 'W08', 'w08-e2-f32ibilinear/work/pkg-v3', ['shim/rvv/decls.h.in']),
    ('rvv', 'W09', 'w09-e2-f32velu/work', ['contracts/rvv/contracts.h.in']),
    ('rvv', 'W10', 'w10-e2-f32vsigmoid/work/f32-vsigmoid-v3', ['contracts/rvv/decls.h.in']),
    ('rvv', 'W14', 'w14-e3-f32rmax/work/pkg-v3', ['contracts/rvv/decls.h.in']),
    ('hvx', 'W15', 'w15-e3-vcopysign/work/relocate-test', ['contracts/include-hvx/qcp_hvx_ptr_ops.h']),
    ('rvv', 'W17', 'w17-e3-rminmax-family/work/pkg-v3', ['lib/contracts/rvv/decls.h.in']),
    ('rvv', 'W22', 'w22-e3-f32qs8cvt/work/pkg-v3', ['contracts/rvv/decls.h.in']),
]

norm = lambda s: re.sub(r'\s+', ' ', s).strip()
# signature = (return type + name + (params)) directly followed by a /*@ ... */ contract
PAT = re.compile(r'(?P<sig>[A-Za-z_][\w \t\*]*?\b(?P<name>\w+)\s*\((?P<params>[^;{}()]*)\))\s*(?P<c>/\*@.*?\*/)\s*(?P<tail>;|//@@BODY|\{)?', re.S)


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def main():
    res = []
    for isa, pkg, root, files in SRC:
        for f in files:
            p = B + root + '/' + f
            t = open(p, errors='replace').read()
            fsha = sha(p)
            for m in PAT.finditer(t):
                name = m.group('name')
                if name in ('if', 'for', 'while', 'return'):
                    continue
                c = m.group('c')
                if not re.search(r'\b(Require|Ensure)\b', c):
                    continue
                line = t.count('\n', 0, m.start('sig')) + 1
                res.append(dict(isa=isa, pkg=pkg, file=root + '/' + f, file_sha256=fsha, line=line, name=name,
                                sig=norm(m.group('sig')), contract=norm(c[3:-2]),
                                kind=('body' if m.group('tail') in ('//@@BODY', '{') else 'bodyless')))
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(res, open(OUT, 'w'), indent=1)
    print(len(res), 'contracts;', len({(r['isa'], r['name']) for r in res}), 'distinct names')


main()
