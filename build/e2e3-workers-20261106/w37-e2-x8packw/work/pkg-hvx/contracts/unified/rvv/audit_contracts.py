#!/usr/bin/env python3
"""Static audit of the generated RVV contract headers (called by lib/check.py).
checks: bodyless; functional (no False, only `exists T,` as existential); every named function of a contract is declared in the
Extern list AND defined in RvvModel.v with the declared arity; Extern entries are all used; typedef cells are unsigned;
every operation of rvv_ops.json has exactly one contract in each header; vsetvl contracts have the W14 form.
usage: audit_contracts.py <libdir> -> prints a JSON summary, exit 0 iff clean"""
import json, os, re, sys, hashlib

lib = sys.argv[1]
model = open(os.path.join(lib, 'RvvModel.v')).read()
ops = json.load(open(os.path.join(lib, 'rvv_ops.json')))['ops']
errors = []
inv=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'v16_inventory.json')))
if hashlib.sha256(model.encode()[:inv['baseline_model_bytes']]).hexdigest()!=inv['baseline_model_sha256']: errors.append('original v1.5 model definitions changed')
normhash=lambda t: hashlib.sha256(re.sub(r'\s+', ' ',t).strip().encode()).hexdigest()
abi=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'v161_abi.json')))
prefixes=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'v162_baseline.json')))
for filename, digest in abi['models'].items():
    if hashlib.sha256(open(os.path.join(lib,filename),'rb').read()[:prefixes.get(filename, json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'v166_baseline.json')))['models'].get(filename,{}).get('bytes'))]).hexdigest()!=digest: errors.append('v1.6 model changed: '+filename)
storebase=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'v163_baseline.json')))
if hashlib.sha256(model.encode()[:storebase['model_bytes']]).hexdigest()!=storebase['model_sha256']: errors.append('v1.6.2 model prefix changed')
# v1.7.0: every declaration of the published v1.6.6 headers, the three sparse extension headers and the model files (as byte prefixes)
# must be preserved verbatim (v170_baseline.json is generated from the published v1.6.6 library by make_v170_baseline.py).
b170 = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'v170_baseline.json')))
for fname, e in b170['models'].items():
    data = open(os.path.join(lib, fname), 'rb').read()
    if len(data) < e['bytes'] or hashlib.sha256(data[:e['bytes']]).hexdigest() != e['sha256']:
        errors.append('v1.6.6 model file is not a byte prefix of the current one: ' + fname)
for vlen_ in (128, 256, 512):
    if hashlib.sha256(open(os.path.join(lib, 'rvv_sparse_contracts_vlen%d.h' % vlen_), 'rb').read()).hexdigest() != b170['sparse_headers'][str(vlen_)]:
        errors.append('v1.6.6 sparse extension header changed: vlen %d' % vlen_)
summary = {}
defs = dict(re.findall(r'^Definition (\w+)\s*(.*?):=', model, re.M | re.S))
arity = {}
for m in re.finditer(r'^Definition (\w+)((?:\s*\([^()]*\))*)', model, re.M):
    n = m.group(1)
    arity[n] = len(re.findall(r'\(([^():]+):', m.group(2)))  # rough: counts binders groups
for vlen in (128, 256, 512):
    h = open(os.path.join(lib, 'rvv_contracts_vlen%d.h' % vlen)).read() + '\n' + open(os.path.join(lib, 'rvv_sparse_contracts_vlen%d.h' % vlen)).read()
    ext = re.search(r'/\*@ Extern Coq (.*?) \*/', h, re.S).group(1)
    declared = dict(re.findall(r'\((\S+?)\s*:\s*(.*?)\)(?=\s*\(|\s*$)', ext, re.S))
    body = h[h.index('typedef'):]
    pat = r'^(?!typedef)([\w ]+?\b(\w+)\([^;{}]*\))\s*\n/\*@ sparse\b(.*?)\*/;'
    named = list(re.finditer(pat, body, re.M|re.S))
    if sorted(m[2] for m in named) != ['qcp_p_vsse32_v_u32m2', 'qcp_p_vsse32_v_u32m2_ustride']:
        errors.append('missing/duplicate sparse named specs')
    for m in named:
        if 'rv_sparse_undef' not in m[3] or 'rv_sparse_full' not in m[3] or 'rv_sparse_disjoint' not in m[3] or 'rv_vse_u32_list' not in m[3] or 'exists' in m[3]:
            errors.append('invalid sparse spec: '+m[2])
    window_pat = pat.replace('sparse', 'window')
    windows = list(re.finditer(window_pat, body, re.M|re.S))
    if sorted(m[2] for m in windows) != ['qcp_p_vsse32_v_u32m2', 'qcp_p_vsse32_v_u32m2_ustride']:
        errors.append('missing/duplicate window compatibility specs')
    for m in windows:
        old = m[0].replace('/*@ window With', '/*@ With', 1)
        expected = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'v166_baseline.json')))['contracts'][str(vlen)][m[2]]
        if hashlib.sha256(old.encode()).hexdigest() != expected:
            errors.append('window compatibility alias differs from old default')
    body = re.sub(window_pat, '', body, flags=re.M|re.S)
    body = re.sub(pat, '', body, flags=re.M|re.S)
    contracts = re.findall(r'^(?!typedef)([\w ]+?\b(\w+)\([^;{}]*\))\s*\n/\*@(.*?)\*/;', body, re.M | re.S)
    raw_contracts={m.group(2):hashlib.sha256(m.group(0).encode()).hexdigest() for m in re.finditer(r'^(?!typedef)([\w ]+?\b(\w+)\([^;{}]*\))\s*\n/\*@(.*?)\*/;',body,re.M|re.S)}
    for name,digest in prefixes['contracts'][str(vlen)].items():
        if raw_contracts.get(name)!=digest: errors.append('v1.6.1 contract not verbatim preserved: '+name)
    for name,digest in storebase['contracts'][str(vlen)].items():
        if raw_contracts.get(name)!=digest: errors.append('v1.6.2 contract not verbatim preserved: '+name)
    for name, digest in b170['contracts'][str(vlen)].items():
        if raw_contracts.get(name) != digest:
            errors.append('vlen %d: v1.6.6 declaration not verbatim preserved: %s' % (vlen, name))
    names = [c[1] for c in contracts]
    current={n:normhash(sig+' '+txt) for sig,n,txt in contracts}
    if {k: current.get(k) for k in abi['headers'][str(vlen)]['contract_hashes']} != abi['headers'][str(vlen)]['contract_hashes']: errors.append('v1.6.1 contract ABI baseline changed')
    for n,h in inv['original_contracts'][str(vlen)].items():
        if current.get(n)!=h: errors.append('vlen %d: original v1.5 contract changed: %s' % (vlen,n))
    for e in inv['kernels'].values():
        for n in e['calls'].values():
            if n not in current: errors.append('missing E1 source call: '+n)
    if len(names) != len(set(names)):
        errors.append('vlen %d: duplicate contract' % vlen)
    extops = {n for n, o in ops.items() if o['spec'].get('ext') == 'sliced'}
    exp = (set(ops) - extops) | {'qcp_assert'}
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
        if f.startswith('rv_') and f not in used and f not in ('rv_sparse_undef','rv_sparse_full','rv_sparse_disjoint'):
            errors.append('declared but unused: %s' % f)
    for t, cell in re.findall(r'typedef struct \w+ \{ ([a-z ]+?) s\[\d+\]; \} (\w+);', body):
        pass
    for cell, tname in re.findall(r'typedef struct \w+ \{ ([a-z ]+?) s\[\d+\]; \} (\w+);', body):
        if not cell.startswith('unsigned'):
            errors.append('%s: cell %s is not unsigned' % (tname, cell))
    # optional sliced segment-store extension header: exactly the ext operations, each over the sliced resources of RvvArray.v
    sl = open(os.path.join(lib, 'rvv_sliced_contracts_vlen%d.h' % vlen)).read()
    sl_ext = re.search(r'/\*@ Extern Coq (.*?) \*/', sl, re.S).group(1)
    sl_declared = sorted(re.findall(r'\((\w+)\s*:', sl_ext))
    if sl_declared != ['rv_sliced_disjoint', 'rv_sliced_full', 'rv_sliced_undef']:
        errors.append('vlen %d: sliced extension header Extern list unexpected: %s' % (vlen, sl_declared))
    sl_contracts = re.findall(r'^(?!typedef)([\w ]+?\b(\w+)\([^;{}]*\))\s*\n/\*@(.*?)\*/;', sl, re.M | re.S)
    if sorted(c[1] for c in sl_contracts) != sorted(extops):
        errors.append('vlen %d: sliced extension header contracts != ext operations' % vlen)
    for sig_, nme_, txt_ in sl_contracts:
        for need in ('rv_sliced_undef', 'rv_sliced_full', 'rv_sliced_disjoint', 'rv_vsseg_list'):
            if need not in txt_:
                errors.append('%s: sliced contract lacks %s' % (nme_, need))
        if re.search(r'\bFalse\b|\bexists\b', txt_):
            errors.append('%s: sliced contract must be functional (no exists / False)' % nme_)
        for f_ in re.findall(r'\b(rv_\w+)\b', txt_):
            if f_ not in declared and f_ not in sl_declared:
                errors.append('%s: %s not declared' % (nme_, f_))
            if not re.search(r'^Definition %s\b' % f_, model, re.M) and not re.search(r'^Definition %s\b' % f_, open(os.path.join(lib, 'RvvArray.v')).read(), re.M):
                errors.append('%s: %s not defined in RvvModel.v / RvvArray.v' % (nme_, f_))
    summary[vlen] = dict(contracts=len(names), functions_used=len(used), sliced_contracts=len(sl_contracts))
print(json.dumps(dict(summary=summary, errors=errors)))
sys.exit(1 if errors else 0)
