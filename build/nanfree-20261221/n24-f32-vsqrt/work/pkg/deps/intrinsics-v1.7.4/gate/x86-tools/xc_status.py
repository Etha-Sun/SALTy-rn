import sys, os, json, re
d = sys.argv[1]
m = json.load(open(os.path.join(d, 'xc_manifest.json')))
ok, bad, todo = [], [], []
for f in m['files']:
    base = os.path.join(d, f['file'])
    if os.path.exists(base[:-2] + '.vo'):
        ok.append(f)
    else:
        log = base + '.log'
        t = open(log).read() if os.path.exists(log) else ''
        (bad if 'Error' in t else todo).append((f, re.sub(r'\s+', ' ', t[-220:])))
print('ok', len(ok), 'bad', len(bad), 'not-finished', len(todo))
import collections
print(collections.Counter(f['kind'] for f in ok))
for f, t in bad:
    print('BAD', f['lemma'], f['kind'], f.get('status'), '|', t)
for f, t in todo:
    print('TODO', f['lemma'], f['kind'])
