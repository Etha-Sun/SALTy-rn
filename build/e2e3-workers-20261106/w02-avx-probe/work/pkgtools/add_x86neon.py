"""add_x86neon.py <tool-dir>: add the combined-unit profile `x86neon` (x86 parse settings + R25, union of the vector-type and heap-write regexes)
to the tool copy's config.json and to the --isa choices. Config-only; no rewriting logic changes."""
import copy
import json
import sys
from pathlib import Path

tool = Path(sys.argv[1])
cfgp = tool / 'config.json'
d = json.loads(cfgp.read_text())
if 'x86neon' not in d['isa']:
    x = copy.deepcopy(d['isa']['x86'])
    n = d['isa']['neon']
    x['enable_r25'] = True
    x['vector_type_regex'] = '(?:' + x['vector_type_regex'] + ')|(?:' + n['vector_type_regex'] + ')'
    x['heap_write_regex'] = '(?:' + x['heap_write_regex'] + ')|(?:' + n['heap_write_regex'] + ')'
    d['isa']['x86neon'] = x
    cfgp.write_text(json.dumps(d, indent=2) + '\n')
py = tool / 'rvv_ptr_lower.py'
t = py.read_text()
old = 'choices=["rvv", "neon", "x86"]'
if old in t:
    py.write_text(t.replace(old, 'choices=["rvv", "neon", "x86", "x86neon"]'))
print('ok')
