import json, sys
d = json.load(open(sys.argv[1]))
print({k: v for k, v in d.items() if k != 'records'})
for r in d['records']:
    if r['exit_code'] != 0:
        print(r['label'], r['exit_code'], r['seconds'])
print(len(d['records']))
