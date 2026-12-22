import json, sys
inv = json.load(open('inventory.json'))
for n in sorted(inv['functions']):
    ent = inv['functions'][n]
    if len(ent) != 1 and not (len(set(k.split(':')[0] for k in ent)) == 1): continue
    if len(ent) > 1 and len(set(k.split(':')[0] for k in ent)) != 1: continue
    for pk, e in ent.items():
        print('=' * 6, n, pk)
        print('   ', e['head'], e['contract'][:900])
        for dn, d in e['defs'].items():
            print('    [%s] %s' % (d['file'].split('/')[-1], d['text'][:600]))
        break
