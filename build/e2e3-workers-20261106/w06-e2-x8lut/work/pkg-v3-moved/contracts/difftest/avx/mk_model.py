#!/usr/bin/env python3
# usage: mk_model.py coq_output.txt model.txt
# Turns the Compute output of Driver.v into one line per case: "name in... | out..."
import re, sys
txt = open(sys.argv[1]).read()
parts = re.split(r'"@@(\w+)"', txt)
# parts = [prefix, name1, body1, name2, body2, ...]
out = []
pat = re.compile(r'\[([^\[\]]*)\]\s*,\s*\[([^\[\]]*)\]')
for name, body in zip(parts[1::2], parts[2::2]):
    n = 0
    for m in pat.finditer(body):
        ins = re.findall(r'-?\d+', m.group(1))
        outs = re.findall(r'-?\d+', m.group(2))
        out.append('%s %s | %s\n' % (name, ' '.join(ins), ' '.join(outs)))
        n += 1
    assert n > 0, name
open(sys.argv[2], 'w').writelines(out)
