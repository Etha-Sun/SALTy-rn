#!/usr/bin/env python3
"""Compile lib files in dependency order inside a run dir:  cc_lib.py <dir> file1.v file2.v ... [-- parallel files]
Namespace X86Lib -> <dir>.   Prints rc per file."""
import sys, os, subprocess, json
from concurrent.futures import ThreadPoolExecutor
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1])
args = sys.argv[2:]
seq = args[:args.index('--')] if '--' in args else args
par = args[args.index('--') + 1:] if '--' in args else []


def one(f):
    log = open(os.path.join(d, f + '.log'), 'w')
    r = subprocess.run([ENV] + FL + ['-Q', d, 'X86Lib', os.path.join(d, f)], stdout=log, stderr=subprocess.STDOUT, timeout=7000, cwd=d)
    return f, r.returncode


rc = 0
for f in seq:
    print(*one(f), flush=True)
with ThreadPoolExecutor(32) as ex:
    for f, r in ex.map(one, par):
        print(f, r, flush=True)
        rc |= r
sys.exit(rc)
