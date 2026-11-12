#!/usr/bin/env python3
"""Coverage of the cross-check: every (package, named Coq function) of inventory.json (RVV entries; HVX handled by lib/hvx/crosscheck) must be
mentioned (as a whole word) in an XC_*.v file of the package's directory.  usage: coverage.py <inventory.json> <crosscheck dir> -> JSON, exit 0 iff complete"""
import glob, json, os, re, sys

inv = json.load(open(sys.argv[1]))
xc = sys.argv[2]
DIRS = {'W06': 'W06rvv'}
pairs = {}
for k, e in inv['functions'].items():
    if e['isa'] != 'rvv':
        continue
    for x in e['entries']:
        for n in x['named_coq_functions']:
            pairs.setdefault((x['package'], n), set()).add(e['function'])
missing, covered = [], 0
text = {}
for (pkg, n) in sorted(pairs):
    d = DIRS.get(pkg, pkg)
    if d not in text:
        text[d] = '\n'.join(open(f).read() for f in glob.glob(os.path.join(xc, d, 'XC_*.v')))
    if re.search(r'(?<![\w])%s(?![\w])' % re.escape(n), text[d]):
        covered += 1
    else:
        missing.append('%s.%s' % (pkg, n))
print(json.dumps(dict(pairs=len(pairs), covered=covered, missing=missing)))
sys.exit(1 if missing else 0)
