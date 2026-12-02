#!/usr/bin/env python3
"""Exact comparison of the callee contract of a kernel as written in two different QCP input texts.

A "contract" is the whole declaration of the kernel function: return type, name, parameter list (including parameter names and qualifiers) and the
`/*@ With ... Require ... Ensure ... */` annotation, up to and including the terminator (`;` for a bare contract, `{` for the definition that the
per-kernel proof uses).  The only normalisation is whitespace: every run of whitespace becomes one space.  Nothing else (no substring test, no
dropping of qualifiers, no matching by name alone); see norm() for the exact rule.

Used by proof/check.py (gate "contract equality", COMMON-RULES gate requirement 1):
    extract(text, name)      -> (normalised contract text, terminator)           raises ValueError when the declaration is not found exactly once
    equal(a, b)              -> bool                                             exact equality of normalised contracts
    mutants(text, name)      -> [(description, mutated text)]                    single-character / single-token mutations of one contract, for the
                                                                                 mutation self-test (each of them must make `equal` fail)
CLI:  contract_eq.py NAME FILE1 FILE2   exit 0 iff the contract of NAME is identical in both files (terminator ignored)
"""
import re
import sys


_OPCH = set('-+&|<>=!:*/%^~.@#?')


def norm(s):
    """Whitespace-only normalisation: a run of whitespace is dropped, except where dropping it would join two characters into one different token
    (word|word, or two operator characters); there it becomes one space.  `( size_t batch` == `(size_t batch`, but `a - -b` != `a--b`."""
    out = []
    for m in re.finditer(r'(\s*)(\w+|[^\s\w])', s):
        ws, tok = m.group(1), m.group(2)
        if out and ws:
            a, b = out[-1][-1], tok[0]
            if (a.isalnum() or a == '_') and (b.isalnum() or b == '_') or (a in _OPCH and b in _OPCH):
                out.append(' ')
        out.append(tok)
    return ''.join(out)


def _locate(text, name):
    """(start, end_of_contract_comment, terminator) of the unique declaration `<type> name(...) /*@ ... */ (;|{)` at the start of a line."""
    hits = list(re.finditer(r'^[ \t]*(?:void|int)[ \t]+' + re.escape(name) + r'[ \t]*\(', text, re.M))
    if len(hits) != 1:
        raise ValueError('%s: %d declarations found (need exactly 1)' % (name, len(hits)))
    m = hits[0]
    i = m.end()
    depth = 1
    while depth and i < len(text):
        depth += (text[i] == '(') - (text[i] == ')')
        i += 1
    if depth:
        raise ValueError('%s: unbalanced parameter list' % name)
    j = i
    while text[j].isspace():
        j += 1
    if not text.startswith('/*@', j):
        raise ValueError('%s: no /*@ contract right after the signature' % name)
    k = text.index('*/', j) + 2
    t = k
    while text[t].isspace():
        t += 1
    if text[t] not in ';{':
        raise ValueError('%s: contract not followed by ; or {' % name)
    return m.start(), k, text[t]


def extract(text, name):
    s, k, t = _locate(text, name)
    return norm(text[s:k]), t


def drop_restrict(c):
    """The kernel units erase the `restrict` qualifier of the params parameter (`#define restrict` in the shim / frontend header: QCP's C front end
    has no restrict); the spec unit and bridge.c keep it.  Equality modulo exactly this one token is the weakest comparison the gate ever uses."""
    return re.sub(r'\brestrict\b', ' ', c)


def equal(a, b, modulo_restrict=False):
    if modulo_restrict:
        a, b = drop_restrict(a), drop_restrict(b)
    return norm(a) == norm(b)


def whitespace_variant(text, name):
    """The same text with extra whitespace (newline, tab, blanks) inserted at several places of the contract; must still compare equal."""
    s, k, _ = _locate(text, name)
    c = text[s:k]
    c = c.replace('Require', '  \n\t Require', 1).replace('(', '( \n ', 1).replace(',', ' ,\n    ', 1).replace('*/', '\n */', 1)
    return text[:s] + c + text[k:]


def mutants(text,name):
    s,k,_=_locate(text,name);c=text[s:k];out=[]
    def edit(label,pos,new,width=1):out.append((label,text[:s]+c[:pos]+new+c[pos+width:]+text[k:]))
    r=c.index('Require');e=c.index('Ensure');w=c.index('With')
    d=re.search(r'\d',c[r:e]);base=r;label='Require digit'
    if d is None:d=re.search(r'\d',c[e:]);base=e;label='Ensure digit'
    assert d is not None
    edit(label,base+d.start(),str((int(d[0])+1)%10))
    q=c.find('==',r,e)
    if q>=0:edit('Require comparison',q,'!=',2)
    else:q=c.index('&&',r,e);edit('Require connective',q,'||',2)
    model='reference_output' if 'reference_output' in c[e:] else 'output_related'
    q=c.index(model,e);edit('Ensure model',q,'x')
    q=c.index(name);edit('function name',q+len(name)-1,'x' if name[-1]!='x' else 'y')
    q=c.index('const int8_t');edit('signature const',q,'',len('const '))
    q=c.index('(zp:',w);edit('With variable',q+2,'q')
    q=c.index('capacity',r);edit('Require capacity',q,'x')
    return out
