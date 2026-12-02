import json
j = json.load(open('/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w32-intr-rvv-hvx/work/inventory.json'))
for P in ['W07', 'W22', 'W08']:
    nf = {}
    cl = set()
    for k, e in j['functions'].items():
        for x in e['entries']:
            if x['package'] == P and e['isa'] == 'rvv':
                for n in x['named_coq_functions']:
                    nf.setdefault(n, []).append(e['function'])
                cl |= set(x['coq_closure'])
    print(P)
    for n, v in sorted(nf.items()):
        print('  ', n, v)
    print('  closure:', sorted(cl))
