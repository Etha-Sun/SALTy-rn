#!/usr/bin/env python3
"""Non-emptiness statement of `equivalent`, generated mechanically from spec.c (check.py gate s8).

witness_statement(spec_text, cap) -> Coq text  `Definition witness_cap := cap.  Definition witness_statement : Prop := exists <all variables>, <pure conjuncts of the
Require> /\ <pairwise disjointness of the extents of the heap atoms>.`  The proof in proof/witness/NonEmpty.v must prove `witness_statement` for a concrete call; the
statement cannot deviate from the Require of spec.c because check.py regenerates it.  Supported grammar: integer comparisons, +, *, calls of Coq functions,
`&&`, and the heap atoms PtrArray/CharArray/UCharArray::full(addr, n, list) and store(&(p->scalar.x), type, v)."""
import re


def _split_top(s, op):
    parts, depth, cur, i = [], 0, '', 0
    while i < len(s):
        c = s[i]
        if c in '([':
            depth += 1
        elif c in ')]':
            depth -= 1
        if depth == 0 and s.startswith(op, i):
            parts.append(cur)
            cur = ''
            i += len(op)
            continue
        cur += c
        i += 1
    parts.append(cur)
    return [p.strip() for p in parts]


def _expr(e):
    e = e.strip().replace('==', '=').replace('!=', '<>')
    while True:
        m = re.search(r'(\b[A-Za-z_]\w*)\(([^()]*)\)', e)
        if not m:
            break
        args = ' '.join(a.strip() for a in m.group(2).split(',')) if m.group(2).strip() else ''
        e = e[:m.start()] + '(' + m.group(1) + (' ' + args if args else '') + ')' + e[m.end():]
    return e


def parse_spec(spec_text):
    m = re.search(r'int\s+equivalent\s*\((.*?)\)\s*/\*@\s*With(.*?)Require(.*?)Ensure', spec_text, re.S)
    params, withs, req = m.group(1), m.group(2), m.group(3)
    pv = [p.strip().split()[-1].lstrip('*') for p in params.split(',')]
    wv = re.findall(r'\((\w+)\s*:\s*([^)]*(?:\([^)]*\))?[^)]*)\)', withs)
    return pv, wv, req


def witness_statement(spec_text, cap):
    spec_text = re.sub(r'/\*(?!@).*?\*/', ' ', spec_text, flags=re.S)
    pv, wv, req = parse_spec(spec_text)
    req = ' '.join(req.split())
    conj = _split_top(req, '&&')
    spatial = [c for c in conj if '::full' in c or c.startswith('store(')]
    pure = [c for c in conj if c not in spatial]
    assert len(spatial) == 1, spatial       # the heap is one `*` chain: it is the last conjunct
    atoms = _split_top(spatial[0], '*')
    ext = []
    for a in atoms:
        m = re.fullmatch(r'(PtrArray|CharArray|UCharArray)::full\((.*)\)', a)
        if m:
            args = _split_top(m.group(2), ',')
            size = 8 if m.group(1) == 'PtrArray' else 1
            ext.append((_expr(args[0]), size, _expr(args[1])))
            continue
        m = re.fullmatch(r'store\(&\((\w+)->scalar\.(min|max)\),\s*(\w+(?: \w+)?),\s*(\w+)\)', a)
        assert m, a
        if m.group(2) == 'min':
            ext.append((m.group(1), 8, '1'))       # the params struct: both scalar fields are within [params, params + 8)
    vars_ = ['(%s : %s)' % (n, t.strip()) for n, t in wv] + ['(%s : Z)' % p for p in pv]
    body = [_expr(c).replace('RVV_CAP', 'witness_cap') for c in pure]
    for i in range(len(ext)):
        for j in range(i + 1, len(ext)):
            ai, si, ni = ext[i]
            aj, sj, nj = ext[j]
            body.append('(%s + %d * %s <= %s \\/ %s + %d * %s <= %s)' % (ai, si, ni, aj, aj, sj, nj, ai))
    return ('Definition witness_cap : Z := %d.\nDefinition witness_statement : Prop :=\n  exists %s,\n    %s.\n' % (cap, ' '.join(vars_), ' /\\\n    '.join(body)))


if __name__ == '__main__':
    import sys
    print(witness_statement(open(sys.argv[1]).read(), int(sys.argv[2])))
