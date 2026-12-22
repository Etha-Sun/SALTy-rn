"""Library scope table (from inventory.json): intrinsic -> semantic class, packages using it, element-memory kind."""
import json, re, collections
inv = json.load(open('inventory.json'))
dev = json.load(open('logs/dev_names.json'))
rows = []
for n, ent in sorted(inv['functions'].items()):
    if n in ('qcp_assert', 'unaligned_store_u16', 'unaligned_store_u32'):
        continue
    pk = sorted(set(k.split(':')[0] for k in ent))
    s = n.replace('qcpo_', '')
    if n.startswith('qcp_copy'):
        cls = 'helper (R31 copy)'
    elif re.search(r'_mm(256)?_(add|mul)_ps$', s):
        cls = 'RELATION (NaN lanes)'
    elif re.search(r'_mm(256)?_(sub|div)_ps$', s):
        cls = 'exact (SDM first-source NaN rule)'
    elif re.search(r'fm(add|sub)_ps$|fnmadd_ps$', s):
        cls = 'RELATION (NaN lanes)'
    elif 'castps128_ps256' in s or 'undefined' in s:
        cls = 'EXISTS (undefined bits)'
    elif re.search(r'load|store', s):
        cls = 'memory (exact)'
    else:
        cls = 'exact'
    rows.append((s, cls, pk))
cnt = collections.Counter(r[1] for r in rows)
print(cnt)
extra = sorted(set(sum(dev.values(), [])) - set(inv['functions']))
out = ['| 内置函数 | 类别 | 使用它的已批准包 |', '|---|---|---|']
for s, c, pk in rows:
    out.append('| `%s` | %s | %s |' % (s, c, ' '.join(pk)))
open('logs/scope_table.md', 'w').write('\n'.join(out) + '\n\n在开发中的包额外用到（不属于正式范围）: ' + ', '.join('`%s`' % e.replace('qcpo_', '') for e in extra) + '\n')
print(len(rows), 'rows;', 'extra', extra)
