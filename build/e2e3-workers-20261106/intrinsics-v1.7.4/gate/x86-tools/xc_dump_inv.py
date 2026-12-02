#!/usr/bin/env python3
"""xc_dump_inv.py <inventory.json> : print every contract (name, package key, params, contract, named functions) compactly."""
import json, sys
inv = json.load(open(sys.argv[1]))
for cname, ents in sorted(inv['functions'].items()):
    for key, e in ents.items():
        print('##', cname, key)
        print('   P:', e['params'])
        print('   C:', e['contract'])
        print('   N:', e['named'])
