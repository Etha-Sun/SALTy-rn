#!/usr/bin/env python3
"""One-time generator of rvv/v170_baseline.json: sha256 of every v1.6.6 RVV declaration (raw text, per VLEN), of the three sparse
extension headers (whole file) and of the append-only model files, taken from the PUBLISHED library v1.6.6.
usage: make_v170_baseline.py <published intrinsics-v1.6.6 dir> <out json>"""
import hashlib, json, re, sys

pub, out = sys.argv[1], sys.argv[2]
PAT = r'^(?!typedef)([\w ]+?\b(\w+)\([^;{}]*\))\s*\n/\*@(.*?)\*/;'
res = dict(source='published intrinsics-v1.6.6', contracts={}, sparse_headers={}, headers_prefix={}, models={})
for v in (128, 256, 512):
    h = open('%s/rvv/rvv_contracts_vlen%d.h' % (pub, v)).read()
    body = h[h.index('typedef'):]
    res['contracts'][str(v)] = {m.group(2): hashlib.sha256(m.group(0).encode()).hexdigest() for m in re.finditer(PAT, body, re.M | re.S)}
    res['sparse_headers'][str(v)] = hashlib.sha256(open('%s/rvv/rvv_sparse_contracts_vlen%d.h' % (pub, v), 'rb').read()).hexdigest()
for f in ('RvvModel.v', 'RvvArray.v', 'RvvNan.v', 'DiffLib.v'):
    b = open('%s/rvv/%s' % (pub, f), 'rb').read()
    res['models'][f] = dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest())
json.dump(res, open(out, 'w'), indent=1, sort_keys=True)
print({v: len(c) for v, c in res['contracts'].items()})
