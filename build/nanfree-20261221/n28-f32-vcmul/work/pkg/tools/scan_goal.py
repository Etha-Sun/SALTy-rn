#!/usr/bin/env python3
"""Scan QCP-generated *_goal.v files for left-hand sides that hold two points-to atoms on the same address
(`p |-> a ** p |->_`, `p |-> a ** p |-> b`, UndefStructPred(&x) ** x.field |-> ..), the symptom of defect B1.

usage: scan_goal.py [--list] [--func PREFIX] FILE_OR_DIR...
Streams the files (some are > 100 MB). Prints one line per file and, with --list, one line per offending VC.
Limits (reported in REPORT.md): address equality is textual after whitespace normalisation; atoms that are not
`|->`/`|->_`/UndefStructPred (arrays, user predicates) are not examined.
"""
import os, re, sys, collections

ATOM = re.compile(r'^\(\((.+)\) # (\S+)\s+\|->(_|\s.*)?\)$')
UNDEF = re.compile(r'^\(UndefStructPred\S*\s+(.+?)\s*\)$')
FIELD = re.compile(r'^&\(\(?\s*(.+?)\s*\)?->ₛ\s*"[^"]+"\)$')


def norm(s):
    return re.sub(r'\s+', ' ', s).replace('( ', '(').replace(' )', ')').strip()


def lhs_blocks(lines):
    """yield lists of LHS atom lines, one per `|--` in the definition body (lines before each |--)."""
    cur = []
    for l in lines:
        t = l.strip()
        if t.startswith('|--') or ' |-- ' in t or t.endswith('|--'):
            yield cur
            cur = []
            rest = t.split('|--', 1)[1]
            # same-line RHS: ignore
            continue
        cur.append(t)
    return


def atoms_of(block):
    out = []
    for t in block:
        t = re.sub(r'^\*\*\s*', '', t).strip()
        if not t:
            continue
        m = ATOM.match(t)
        if m:
            out.append(('pt', norm(m.group(1)), m.group(3) is not None and m.group(3).strip() == '_', t))
            continue
        m = UNDEF.match(t)
        if m:
            out.append(('undef', norm(m.group(1)), True, t))
    return out


def dups(atoms):
    """return list of (address, [atoms]) with >= 2 atoms on one address (struct-undef vs field counts)."""
    by = collections.defaultdict(list)
    for kind, addr, und, t in atoms:
        by[addr].append((kind, und, t))
    res = []
    for a, v in by.items():
        if len(v) >= 2:
            res.append((a, v))
    # UndefStructPred(&x) vs fields of x
    undefs = [a for k, a, u, t in atoms if k == 'undef']
    for k, a, u, t in atoms:
        if k == 'pt':
            m = FIELD.match(a)
            if m and norm(m.group(1)) in undefs:
                res.append((a, [('field-of-undef-struct', u, t)]))
    return res


def scan_file(path, want_func=None):
    nvc = 0
    natoms = 0
    bad = []
    name = None
    body = []
    started = False

    def finish():
        nonlocal nvc, natoms
        if name is None:
            return
        nvc += 1
        found = []
        for blk in lhs_blocks(body):
            at = atoms_of(blk)
            natoms += len(at)
            ds = dups(at)
            if ds:
                found.extend(ds)
        if found:
            bad.append((name, found))

    with open(path, errors='replace') as f:
        for line in f:
            if line.startswith('Definition '):
                finish()
                m = re.match(r'Definition (\S+) :=', line)
                name = m.group(1) if m else None
                if name and want_func and not name.startswith(want_func):
                    name = None
                body = []
                if name and line.rstrip().endswith('.'):
                    # one-line definition (e.g. X := pure -> aux); nothing to scan
                    name = None
                continue
            if name is not None:
                if line.rstrip('\n') == '.':
                    finish()
                    name = None
                    body = []
                else:
                    body.append(line.rstrip('\n'))
        finish()
    return nvc, bad, natoms


def main():
    args = sys.argv[1:]
    listing = False
    func = None
    while args and args[0].startswith('--'):
        a = args.pop(0)
        if a == '--list':
            listing = True
        elif a == '--func':
            func = args.pop(0)
    files = []
    for a in args:
        if os.path.isdir(a):
            for r, _, fs in os.walk(a):
                for fn in fs:
                    if fn.endswith('_goal.v'):
                        files.append(os.path.join(r, fn))
        else:
            files.append(a)
    tot_vc = tot_bad = tot_at = 0
    for p in sorted(files):
        nvc, bad, nat = scan_file(p, func)
        tot_at += nat
        tot_vc += nvc
        tot_bad += len(bad)
        print('%s: %d VCs, %d LHS points-to atoms examined, %d VCs with duplicate-address LHS' % (p, nvc, nat, len(bad)))
        if listing:
            for name, found in bad:
                a, v = found[0]
                print('   %s  [%d dup addrs] e.g. %s  x%d' % (name, len(found), a[:100], len(v)))
    print('TOTAL: %d VCs, %d LHS atoms examined, %d VCs with duplicate-address LHS in %d files' % (tot_vc, tot_at, tot_bad, len(files)))


if __name__ == '__main__':
    main()
