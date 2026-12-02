import json, sys, re
inv = json.load(open('inventory.json'))
want = sys.argv[1:]
multi = '--multi' in want
want = [w for w in want if not w.startswith('--')]
names = sorted(inv['functions'])
for n in names:
    ent = inv['functions'][n]
    if want and not any(w in n for w in want):
        continue
    if multi and len(ent) < 2:
        continue
    print('=' * 8, n, list(ent))
    # group by identical normalized contract text
    groups = {}
    for pk, e in ent.items():
        groups.setdefault(e['head'] + ' ' + e['contract'], []).append(pk)
    for t, pks in groups.items():
        print('  --', pks)
        print('    ', t[:1500])
    # defs
    shown = set()
    for pk, e in ent.items():
        for dn, d in e['defs'].items():
            key = (dn, d['text'])
            if key in shown: continue
            shown.add(key)
            print('    [def %s %s] %s' % (pk, d['file'], d['text'][:700]))
