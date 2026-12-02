"""Call-closure check of gate g12 (x16 package).  Input: the preprocessed unit text that QCP verified (`<unit>_exp.c`, comments kept) and the pinned
library headers.  Every function reachable from the entry function must be
  * defined in the unit WITH a body and a QCP contract: its body is verified by the unit (its safety/return VCs must exist in the goal file), or
  * declared WITHOUT a body with a contract that appears (whitespace normalised, same name and signature) in a pinned library header: an
    intrinsic contract (or a helper contract) of the shared, reviewed library.
Nothing else is allowed (no uncontracted callee)."""
import re

KEYWORDS = {'if', 'while', 'for', 'switch', 'return', 'sizeof', 'else', 'do', 'case', 'typeof', '__typeof__', 'defined'}
ITEM = re.compile(r'(?P<ret>[A-Za-z_][\w \t\*]*?)\b(?P<name>[A-Za-z_]\w*)\s*\((?P<params>[^;{}()]*(?:\([^()]*\)[^;{}()]*)*)\)\s*(?:XNN_OOB_READS\s*)?'
                  r'(?P<contract>/\*@(?:(?!\*/).)*\*/)?\s*(?P<end>[;{])', re.S)


def norm(s):
    return ' '.join(s.split())


def _strip_plain_comments(text):
    """remove comments that are not QCP annotations (/*@ ... */ is kept)"""
    out, i = [], 0
    while i < len(text):
        if text.startswith('/*@', i):
            j = text.index('*/', i) + 2
            out.append(text[i:j])
            i = j
        elif text.startswith('/*', i):
            i = text.index('*/', i) + 2
        elif text.startswith('//', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def _body(text, brace):
    depth, i = 0, brace
    while True:
        c = text[i]
        depth += (c == '{') - (c == '}')
        i += 1
        if depth == 0:
            return text[brace:i], i


def parse_items(text):
    """returns {name: [ {params, contract, body or None, ret} ]} for every function declaration / definition at top level"""
    text = _strip_plain_comments(text)
    items, pos = {}, 0
    while True:
        m = ITEM.search(text, pos)
        if not m:
            return items
        name = m.group('name')
        if name in KEYWORDS or m.group('ret').strip() in ('else', 'return', ''):
            pos = m.start('name') + len(name)
            continue
        body = None
        end = m.end()
        if m.group('end') == '{':
            body, end = _body(text, m.end() - 1)
        items.setdefault(name, []).append({'ret': norm(m.group('ret')), 'params': norm(m.group('params')),
                                           'contract': norm(m.group('contract') or ''), 'body': body})
        pos = end


def calls_in(body, names):
    return {n for n in re.findall(r'\b([A-Za-z_]\w*)\s*\(', body or '') if n in names and n not in KEYWORDS}


def check(unit_text, lib_texts, entry, goal_text):
    """returns (list of error strings, report dict)"""
    errors = []
    unit = parse_items(unit_text)
    lib = {}
    for t in lib_texts:
        for n, v in parse_items(t).items():
            lib.setdefault(n, []).extend(v)
    names = set(unit)
    if entry not in unit or not any(d['body'] for d in unit[entry]):
        return ['entry %s has no body in the unit' % entry], {}
    seen, todo, proved, intrinsics = set(), [entry], [], []
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        defs = [d for d in unit[f] if d['body']]
        decls = [d for d in unit[f] if not d['body']]
        if defs:
            d = defs[0]
            if f != entry and not d['contract']:
                errors.append('%s has a body but no contract' % f)
            if not re.search(r'^Definition %s_(?:safety|return|entail)_wit_\d' % re.escape(f), goal_text, re.M) and f != entry:
                errors.append('no verification conditions of the body of %s in the goal file' % f)
            proved.append(f)
            todo.extend(sorted(calls_in(d['body'], names) - seen))
        else:
            # the declaration that carries the contract must be a verbatim copy (same name, return type, parameters, contract text) of a
            # declaration of the pinned library headers; plain re-declarations without a contract are allowed next to it
            with_contract = [d for d in decls if d['contract']]
            ok = bool(with_contract) and any(l['contract'] == d['contract'] and l['params'] == d['params'] and l['ret'] == d['ret'] and l['body'] is None
                                             for d in with_contract for l in lib.get(f, []))
            if not ok:
                errors.append('%s: bodyless callee whose contract is not (verbatim) in the pinned library headers' % f)
            intrinsics.append(f)
    return errors, {'proved_bodies': sorted(proved), 'library_contracts': sorted(intrinsics)}


def tokens(body):
    """token list of a function body with every comment (also QCP annotations) removed"""
    t = re.sub(r'/\*.*?\*/', ' ', body, flags=re.S)
    t = re.sub(r'//[^\n]*', ' ', t)
    return re.findall(r'[A-Za-z_]\w*|\d+|\S', t)
