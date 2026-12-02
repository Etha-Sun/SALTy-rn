"""Classify the cross-package differences of the x86 contracts (names appearing in >= 2 packages)."""
import json, re, collections, sys
inv = json.load(open('inventory.json'))
STD = set('''Require Ensure With emp store pointer_offset Zlength app sizeof Znth sublist exists forall UIntArray FloatArray IntArray
CharArray UCharArray UInt64Array InFloatArray OutFloatArray full undef_full pre s imm size_t void int float unsigned char const
qcp_r qcp_assert'''.split())


def pkg_of(k): return k.split(':')[0]


def normalize(e):
    t = e['contract']
    t = re.sub(r'With\s*(\([^)]*\)\s*)*', '', t)                     # drop With binders
    for pn in re.findall(r'\b(?:a\d|a|b|p|dst|src|mask|m|v|x|c)\b(?=\s*[,)])', e['params']):
        pass
    names = [x.strip().split()[-1].strip('*') for x in e['params'].split(',') if x.strip()]
    for i, n in enumerate(names):
        t = re.sub(r'\b%s\b' % re.escape(n), 'P%d' % i, t)             # parameters -> P<i>
    t = re.sub(r'\b[a-z][a-z_0-9]*\s*(?=\()', lambda m: m.group(0) if m.group(0).strip() in STD else 'F', t)  # Coq function names
    t = re.sub(r'\b[XYZVWTLMUA]\d?\b', 'V', t)                         # With variables
    t = re.sub(r'\b(?:Znth|b|n|i|k|m|c|tot)\b', 'v', t)
    t = re.sub(r'\bP(\d+)@pre\b', r'P\1', t)
    return re.sub(r'\s+', ' ', t).strip()


feat = lambda t: dict(
    u64='UInt64Array' in t, exists='exists' in t, base_off=('pointer_offset(b' in t or re.search(r'==\s*b\s*\+|-\s*b\)', t) is not None),
    exact_n=('undef_full(p, 8)' in t or 'undef_full(p, 4)' in t or 'undef_full(p, 2)' in t or 'undef_full(p, 1)' in t),
    rest=('- 8' in t or '- 4' in t or 'm - ' in t), imm_eq=bool(re.search(r'imm == 1|a1 == 1', t)), char=('CharArray' in t))
rows = []
cls = collections.Counter()
for n, ent in sorted(inv['functions'].items()):
    if n == 'qcp_assert': continue
    pk = set(pkg_of(k) for k in ent)
    if len(pk) < 2: continue
    forms = collections.defaultdict(list)
    for k, e in ent.items():
        forms[normalize(e)].append(pkg_of(k))
    if len(forms) == 1:
        c = 'naming-only (identical after renaming)' if len(set(e['contract'] for e in ent.values())) > 1 else 'identical'
    else:
        fs = [feat(e['contract']) for e in ent.values()]
        diffs = [k for k in fs[0] if any(f[k] != fs[0][k] for f in fs)]
        c = 'shape/semantics: ' + ','.join(diffs) if diffs else 'differs in precondition/Ensure detail'
    cls[c.split(':')[0]] += 1
    rows.append((n, sorted(pk), c, len(forms)))
for r in rows: print(r)
print(cls)
json.dump(rows, open('logs/classify.json', 'w'), indent=1)
