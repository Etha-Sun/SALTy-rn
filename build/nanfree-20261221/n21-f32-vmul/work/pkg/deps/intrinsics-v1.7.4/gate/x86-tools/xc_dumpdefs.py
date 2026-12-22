#!/usr/bin/env python3
"""xc_dumpdefs.py <inventory.json> PKG... : print the (deduplicated) Coq definitions used by the contracts of the given packages."""
import json, sys
inv = json.load(open(sys.argv[1]))
seen = {}
for cname, ents in inv['functions'].items():
    for key, e in ents.items():
        pk = key.split(':')[0]
        for n, d in e['defs'].items():
            seen.setdefault((pk, n), d['text'])
for pk in sys.argv[2:]:
    print('=====', pk)
    for (p, n), t in sorted(seen.items()):
        if p == pk:
            print(t)
