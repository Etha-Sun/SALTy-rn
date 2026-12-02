#!/usr/bin/env python3
"""Comment-only annotation: for each call to a contract function that takes vectors by value, append
`/*@ where p=&arg, ... */` right after the call, binding each by-value vector parameter to the address of the
caller's variable (QCP cannot infer the parameter's address by itself).  Every by-value vector argument must be
a plain identifier; otherwise the script fails.  usage: where_annot.py <in.c> <entry-function> <header>... <out.c> (only calls after the entry function header)
The C tokens (comments removed) of the output must equal those of the input; this is checked here."""
import re
import sys


def sigs(headers):
    d = {}
    for h in headers:
        for m in re.finditer(r"^(?:[\w ]+?\*?)\s*\*?(\w+)\(([^)]*)\)\s*$", open(h).read(), re.M):
            name, ps = m.group(1), m.group(2)
            if ps.strip() in ("", "void"):
                continue
            params = []
            for p in ps.split(","):
                pm = re.match(r"\s*(?:const\s+)?(__m\d+[id]?)\s+(\w+)\s*$", p)
                params.append(pm.group(2) if pm else None)
            if any(params):
                d[name] = params
    return d


def match_paren(s, i):
    d = 0
    for j in range(i, len(s)):
        if s[j] == "(":
            d += 1
        elif s[j] == ")":
            d -= 1
            if d == 0:
                return j
    raise ValueError("unbalanced")


def split_args(s):
    out, d, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            d += 1
        elif ch == ")":
            d -= 1
        if ch == "," and d == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    out.append(cur)
    return out


def strip_comments(s):
    return re.sub(r"/\*.*?\*/", " ", s, flags=re.S)


def main():
    src, entry, *hdrs, dst = sys.argv[1:]
    text = open(src).read()
    start = text.index("%s(" % entry)
    sg = sigs(hdrs)
    names = "|".join(sorted(sg, key=len, reverse=True))
    out, pos, count = [], 0, 0
    for m in re.finditer(r"\b(%s)\(" % names, text):
        if m.start() < pos or m.start() < start:
            continue
        name = m.group(1)
        op = m.end() - 1
        cl = match_paren(text, op)
        args = [a.strip() for a in split_args(text[op + 1:cl])]
        params = sg[name]
        if len(args) != len(params):
            continue
        binds = []
        for p, a in zip(params, args):
            if p is None:
                continue
            if not re.fullmatch(r"\w+", a):
                raise SystemExit("by-value vector argument of %s is not a plain variable: %s" % (name, a))
            binds.append("%s=&%s" % (p, a))
        out.append(text[pos:cl + 1])
        out.append(" /*@ where %s */" % ", ".join(binds))
        pos = cl + 1
        count += 1
    out.append(text[pos:])
    res = "".join(out)
    tok = lambda s: re.findall(r"\w+|[^\w\s]", strip_comments(s))
    assert tok(res) == tok(text), "token mismatch"
    open(dst, "w").write(res)
    print("where annotations: %d" % count)


if __name__ == "__main__":
    main()
