import json, sys
c = json.load(open('e3-22/tool/rvv_ptr_lower/config.json'))
for k, v in c.get('isa', {}).items():
    print(k, {a: b for a, b in v.items() if str(a).startswith('enable') or a in ('target',)})
print(open('e3-22/dev/out_probe_both/tool/probe_both_exp.normalization.json').read())
print(open('e3-22/dev/run_stage1.sh').read())
