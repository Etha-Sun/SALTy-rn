import json, sys, collections
m = json.load(open(sys.argv[1] + '/xc_manifest.json'))
print('files', len(m['files']))
print(collections.Counter(f['kind'] for f in m['files']))
print(collections.Counter(f.get('status') for f in m['files']))
print('copies', len(m.get('copies', [])), 'not identical:', [(c['pk'], c['cname']) for c in m.get('copies', []) if not c.get('identical')])
cx = [(f['pk'], f['cname']) for f in m['files'] if f['kind'].startswith('cex')]
print('cex', len(cx), cx)
bypk = collections.Counter(f['pk'] for f in m['files'])
print(sorted(bypk.items()))
print('skipped', collections.Counter(s[2] for s in m['skipped']))
