"""Extract top-level Coq Definition/Fixpoint/Function/Notation bodies from a set of .v files."""
import re, os


def strip_comments(t):
    out = []
    i = 0
    depth = 0
    n = len(t)
    while i < n:
        if t.startswith('(*', i):
            depth += 1
            i += 2
            continue
        if depth and t.startswith('*)', i):
            depth -= 1
            i += 2
            out.append(' ')
            continue
        if depth == 0:
            out.append(t[i])
        i += 1
    return ''.join(out)


KW = re.compile(r'(?m)^\s*(?:#\[[^\]]*\]\s*)?(?:Local\s+|Global\s+)?(Definition|Fixpoint|Function|Notation|Inductive|Record)\s+("?[\w\'\.]+"?|\([^)]*\))')


def sentence_end(t, i):
    """index of the '.' that ends the Coq sentence starting at/after i (outside of strings)."""
    n = len(t)
    instr = False
    while i < n:
        c = t[i]
        if instr:
            if c == '"':
                instr = False
        elif c == '"':
            instr = True
        elif c == '.':
            nxt = t[i + 1] if i + 1 < n else ' '
            if nxt in ' \n\t\r' or i + 1 >= n:
                return i
        i += 1
    return n


def defs_in_file(path):
    raw = open(path, errors='replace').read()
    t = strip_comments(raw)
    res = {}
    for m in KW.finditer(t):
        name = m.group(2).strip('"')
        end = sentence_end(t, m.end())
        body = re.sub(r'\s+', ' ', t[m.start():end + 1]).strip()
        res.setdefault(name, []).append(body)
    return res


def comments_before(raw, name):
    """the comment block(s) immediately preceding Definition name (first match)."""
    m = re.search(r'((?:\(\*(?:.|\n)*?\*\)\s*)+)(?:#\[[^\]]*\]\s*)?(?:Local\s+)?(?:Definition|Fixpoint|Function)\s+' + re.escape(name) + r'\b', raw)
    return re.sub(r'\s+', ' ', m.group(1)).strip() if m else ''
