#!/usr/bin/env python3
"""Generate XC_<PKG>.md (lemma inventory) from the XC_*.v files of a cross-check directory: header comment (correspondence text) +
table of every xc_* Lemma/Example with its statement and a result class derived from the statement/name.
usage: gen_md.py <dir>   (the hand-written part is the header comment of the .v files)"""
import glob, os, re, sys

d = sys.argv[1]
pkg = os.path.basename(d.rstrip('/'))
out = ['# 交叉核对 %s（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）' % pkg, '']
for f in sorted(glob.glob(os.path.join(d, 'XC_*.v'))):
    t = open(f).read()
    m = re.match(r'\(\*(.*?)\*\)', t, re.S)
    out += ['## %s' % os.path.basename(f), '', '```', (m.group(1).strip() if m else ''), '```', '',
            '| 引理 | 类别 | 陈述（首行） |', '|---|---|---|']
    for mm in re.finditer(r'^(Lemma|Theorem|Example)\s+(xc_\w+)\s*(.*?)(?=:=|Proof\.)', t, re.M | re.S):
        kind, name, stmt = mm.group(1), mm.group(2), ' '.join(mm.group(3).split())
        if 'checked' in name:
            cls = '有限核对（vm_compute 在给定输入池上相等；未证明）'
        elif kind == 'Example' or 'counterexample' in name or 'vl0' in name or 'shift32' in name or 'nan_payload' in name:
            cls = '反例（vm_compute 证明两者不等，给出具体输入）'
        elif 'nan_eqv' in stmt or 'nan_eqv' in name:
            cls = '相等（至多差 NaN payload：nan_eqv）'
        elif name.startswith('xc_nan'):
            cls = 'NaN 无关性引理'
        else:
            cls = '证明相等 / 蕴含（在所述对应下）'
        out.append('| `%s` | %s | `%s` |' % (name, cls, stmt[:160].replace('|', '\\|')))
    out.append('')
open(os.path.join(d, 'XC_%s.md' % pkg), 'w').write('\n'.join(out))
print(pkg, 'written')
