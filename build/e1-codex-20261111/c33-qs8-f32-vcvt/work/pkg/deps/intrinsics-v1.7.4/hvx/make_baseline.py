#!/usr/bin/env python3
"""Record the v1.6.6 HVX library fingerprint used by check_hvx.py (gate g01b: every v1.6.6 contract block, the header preamble,
hvx_types.h and the five v1.6.6 Coq files must still be present byte for byte in this release).
usage: make_baseline.py <intrinsics-v1.6.6 dir> <out json>"""
import hashlib, json, re, sys
from pathlib import Path

BLOCK = re.compile(r'^void qcp_[A-Za-z0-9_]+\(.*?\*/;\n', re.S | re.M)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def blocks(text):
    return {m.group(0): re.match(r'void (\w+)', m.group(0)).group(1) for m in BLOCK.finditer(text)}


def main():
    d = Path(sys.argv[1]) / 'hvx'
    h = (d / 'hvx_contracts.h').read_text()
    first = BLOCK.search(h).start()
    out = dict(source='intrinsics-v1.6.6/hvx', preamble_sha256=sha(h[:first].encode()), preamble_len=first,
               types_sha256=sha((d / 'hvx_types.h').read_bytes()), blocks={}, coq={}, files={})
    for text, name in blocks(h).items():
        out['blocks'][sha(text.encode())] = name
    for f in ('HvxModel', 'HvxMem', 'HvxViews', 'HvxLemmas', 'HvxStructModel', 'CrossCheck'):
        out['coq'][f + '.v'] = sha((d / 'coq' / (f + '.v')).read_bytes())
    for f in ('hvx_contracts.h', 'hvx_types.h', 'gen_contracts.py', 'check_hvx.py', 'difftest/hvx_dt.c', 'difftest/run_difftest.py', 'difftest/DiffUtil.v',
              'smoke/smoke.c'):
        out['files'][f] = sha((d / f).read_bytes())
    Path(sys.argv[2]).write_text(json.dumps(out, indent=1) + '\n')
    print('blocks', len(out['blocks']))


main()
