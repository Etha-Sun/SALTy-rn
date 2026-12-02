"""Names of x86 intrinsic contracts mentioned by the four in-development packages (read-only reference, not formal scope)."""
import os, re, json, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
DEV = {'W13': 'w13-e3-vtanh', 'W19': 'w19-e3-vexp', 'W25': 'w25-e3-qs8vadd', 'W26': 'w26-e3-transposec'}
inv = json.load(open('inventory.json'))
known = set(inv['functions'])
res = {}
for k, d in DEV.items():
    names = set()
    for root, ds, fs in os.walk(B + d):
        ds[:] = [x for x in ds if x not in ('runs', 'scratch', 'logs', 'out', 'run', 'dev', '.build')]
        for f in fs:
            if f.endswith(('.h', '.h.in')) and 'impl' not in root:
                try:
                    t = read(os.path.join(root, f))
                except Exception:
                    continue
                for m in parse_decls(t):
                    if m['name'].startswith(('qcpo__mm', 'qcp_copy___m')):
                        names.add(m['name'])
    res[k] = sorted(names)
    print(k, len(names), 'new:', sorted(n for n in names if n not in known))
json.dump(res, open('logs/dev_names.json', 'w'), indent=1)
