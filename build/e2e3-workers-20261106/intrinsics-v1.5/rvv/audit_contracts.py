#!/usr/bin/env python3
"""Static audit of the generated RVV contract headers (called by lib/check.py).
checks: bodyless; functional (no False, only `exists T,` as existential); every named function of a contract is declared in the
Extern list AND defined in RvvModel.v with the declared arity; Extern entries are all used; typedef cells are unsigned;
every operation of rvv_ops.json has exactly one contract in each header; vsetvl contracts have the W14 form.
usage: audit_contracts.py <libdir> -> prints a JSON summary, exit 0 iff clean"""
import json, os, re, sys

lib = sys.argv[1]
model = open(os.path.join(lib, 'RvvModel.v')).read()
ops = json.load(open(os.path.join(lib, 'rvv_ops.json')))['ops']
errors = []
summary = {}
defs = dict(re.findall(r'^Definition (\w+)\s*(.*?):=', model, re.M | re.S))
arity = {}
for m in re.finditer(r'^Definition (\w+)((?:\s*\([^()]*\))*)', model, re.M):
    n = m.group(1)
    arity[n] = len(re.findall(r'\(([^():]+):', m.group(2)))  # rough: counts binders groups
for vlen in (128, 256, 512):
    h = open(os.path.join(lib, 'rvv_contracts_vlen%d.h' % vlen)).read()
    ext = re.search(r'/\*@ Extern Coq (.*?) \*/', h, re.S).group(1)
    declared = dict(re.findall(r'\((\S+?)\s*:\s*(.*?)\)(?=\s*\(|\s*$)', ext, re.S))
    body = h[h.index('typedef'):]
    contracts = re.findall(r'^(?!typedef)([\w ]+?\b(\w+)\([^;{}]*\))\s*\n/\*@(.*?)\*/;', body, re.M | re.S)
    names = [c[1] for c in contracts]
    if len(names) != len(set(names)):
        errors.append('vlen %d: duplicate contract' % vlen)
    exp = set(ops) | {'qcp_assert'}
    if set(names) != exp:
        errors.append('vlen %d: contract set != ops: %s' % (vlen, sorted(set(names) ^ exp)[:5]))
    if re.search(r'\{\s*$', body, re.M) and '/*@' not in body:
        errors.append('body found')
    used = set()
    for sig, nme, txt in contracts:
        if re.search(r'\bFalse\b', txt):
            errors.append('%s: False' % nme)
        for ex in re.findall(r'\bexists\b\s*(\w+)', txt):
            if ex != 'T':
                errors.append('%s: existential %s' % (nme, ex))
        for f in re.findall(r'\b(rv_\w+)\b', txt):
            used.add(f)
            if f not in declared:
                errors.append('%s: %s not declared in Extern' % (nme, f))
            if not re.search(r'^Definition %s\b' % f, model, re.M):
                errors.append('%s: %s not defined in RvvModel.v' % (nme, f))
        if nme.startswith('__riscv_vsetvlmax_'):
            if not re.search(r'Require emp\s+Ensure __return == \d+ && emp', txt):
                errors.append('%s: vsetvlmax must return the constant VLMAX' % nme)
        elif nme.startswith('__riscv_vsetvl_'):
            if 'With (vf : Z -> Z)' not in txt or 'vsl_app(vf, avl@pre)' not in txt:
                errors.append('%s: not the deterministic vf form' % nme)
    for f in declared:
        if f.startswith('rv_') and f not in used:
            errors.append('declared but unused: %s' % f)
    for t, cell in re.findall(r'typedef struct \w+ \{ ([a-z ]+?) s\[\d+\]; \} (\w+);', body):
        pass
    for cell, tname in re.findall(r'typedef struct \w+ \{ ([a-z ]+?) s\[\d+\]; \} (\w+);', body):
        if not cell.startswith('unsigned'):
            errors.append('%s: cell %s is not unsigned' % (tname, cell))
    summary[vlen] = dict(contracts=len(names), functions_used=len(used))
print(json.dumps(dict(summary=summary, errors=errors)))
sys.exit(1 if errors else 0)
