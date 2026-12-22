"""Shared helpers for the w30 x86 inventory (read-only access to the approved packages)."""
import os, re, hashlib, json, collections

B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'

# package id -> (root relative to B, [x86 contract files relative to root], [Coq dirs holding the lane/list models])
PKGS = {
 'W02': ('w02-avx-probe/work/e3-22-v3', ['contracts/x86/decls.h.in'], ['contracts/x86/lanes']),
 'W06': ('w06-e2-x8lut/work/pkg-v3', ['contracts/avx.h'], ['contracts']),
 'W07': ('w07-e2-qs8vprelu/work/pkg-v3', ['contracts/x86/x86_decls.h'], ['contracts/x86', 'contracts/common']),
 'W08': ('w08-e2-f32ibilinear/work/pkg-v3', ['shim/x86/decls.h'], ['shim/x86']),
 'W09': ('w09-e2-f32velu/work', ['x86/contracts/avx2/contracts.h'], ['x86/contracts/avx2']),
 'W10': ('w10-e2-f32vsigmoid/work/f32-vsigmoid-v3', ['contracts/avx/decls.h.in'], ['proof/bridge/Lanes']),
 'W12': ('w12-e3-vclamp/work/pkg-v3', ['contracts/avx/avx_s8.h', 'contracts/avx/avx_u8.h'], ['contracts/avx']),
 'W15': ('w15-e3-vcopysign/work/relocate-test', ['contracts/c/x86/decls.h.in'], ['contracts/coq/AvxX']),
 'W16': ('w16-e3-qs8f32cvt/work/pkg-v3', ['contracts/x86/frontend.h'], ['proof/bridge/lanes']),
 'W21': ('w21-e3-f32rmax-avx/work/pkg-v3', ['contracts/x86/decls.h'], ['contracts/x86']),
 'W24': ('w24-e3-vsqrt/work', ['contracts/x86/decls.h.in'], ['contracts/x86/lanes']),
 'W27': ('w27-e3-vcmul/work', ['contracts/x86/decls.h.in'], ['contracts/x86/lanes']),
}

norm = lambda s: re.sub(r'\s+', ' ', s).strip()
sha = lambda b: hashlib.sha256(b).hexdigest()


def read(p):
    return open(p, errors='replace').read()


# A contract declaration: <ret type> name(<params>) /*@ ... */;
DECL = re.compile(r'(?P<head>(?:[A-Za-z_][\w \t\*]*?)\b(?P<name>[A-Za-z_]\w*)\s*\((?P<params>[^;{}()]*(?:\([^;{}()]*\)[^;{}()]*)*)\))\s*(?P<spec>/\*@.*?\*/)\s*;', re.S)


def parse_decls(text):
    """Return list of dicts for every contracted declaration in text (frontend section included)."""
    out = []
    for m in DECL.finditer(text):
        name = m.group('name')
        if name in ('if', 'for', 'while', 'return'):
            continue
        # the head regex may swallow previous lines of type definitions; keep only the last statement fragment
        head = m.group('head')
        head = head.split(';')[-1].split('}')[-1]
        head = re.sub(r'^.*\*/', '', head, flags=re.S)
        head = head.strip().split('\n')[-1].strip()
        out.append(dict(name=name, head=norm(head), params=norm(m.group('params')), spec=norm(m.group('spec')),
                        start=m.start('head')))
    return out
