#!/usr/bin/env python3
"""Insert proof annotations (/*@ ... */ comments only) into a preprocessed C file.

usage: annotate.py <expanded.c> <patches.json> <out.c>

patches.json: list of {"func": name, "anchor": "@BODY" | text, "pos": "before"|"after", "text": "/*@ ... */", "nth": optional 0-based occurrence}
  * "@BODY" is the '{' that opens the function body (contracts / Inv go here or before loops).
  * other anchors are searched inside the function body and must occur exactly once.
Check: the C tokens (comments removed) of the output equal the tokens of the input.
"""
import json
import re
import sys

LEXER = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|[A-Za-z_]\w*|[0-9][A-Za-z0-9_.]*|>>=|<<=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\+=|-=|\*=|/=|%=|&=|\|=|\^=|[^\s]', re.S)


def tokens(text):
    return [m.group() for m in LEXER.finditer(text) if not m.group().startswith(('/*', '//'))]


def body_range(text, name):
    for m in re.finditer(r'(?<![\w])' + re.escape(name) + r'\s*\(', text):
        depth, i = 1, m.end()
        while depth:
            depth += (text[i] == '(') - (text[i] == ')')
            i += 1
        j = i
        while text[j].isspace():
            j += 1
        # skip an annotation comment between signature and body
        while text.startswith('/*@', j):
            j = text.index('*/', j) + 2
            while text[j].isspace():
                j += 1
        if text[j] == '{':
            depth, k = 1, j + 1
            while depth:
                depth += (text[k] == '{') - (text[k] == '}')
                k += 1
            return j, k
    raise SystemExit('function body not found: ' + name)


def main():
    src, patch_file, out = sys.argv[1:4]
    text = open(src).read()
    patches = json.load(open(patch_file))
    edits = []
    for p in patches:
        lo, hi = body_range(text, p['func'])
        if p['anchor'] == '@BODY':
            at = lo
        else:
            body = text[lo:hi]
            nth = p.get('nth')
            if nth is None:
                assert body.count(p['anchor']) == 1, 'anchor not unique/missing in %s: %r (%d)' % (p['func'], p['anchor'], body.count(p['anchor']))
                at = lo + body.index(p['anchor'])
            else:
                assert body.count(p['anchor']) > nth, 'anchor occurrence missing in %s: %r nth=%d' % (p['func'], p['anchor'], nth)
                idx = -1
                for _ in range(nth + 1):
                    idx = body.index(p['anchor'], idx + 1)
                at = lo + idx
            if p['pos'] == 'after':
                at += len(p['anchor'])
        assert re.fullmatch(r'/\*@(?:(?!\*/).)*\*/', p['text'], re.S), 'not a proof comment'
        edits.append((at, p['text']))
    result = text
    for at, comment in sorted(edits, key=lambda e: -e[0]):
        result = result[:at] + '\n' + comment + '\n' + result[at:]
    assert tokens(result) == tokens(text), 'C tokens changed'
    open(out, 'w').write(result)
    print('annotated', len(edits), 'patches; tokens identical:', len(tokens(text)))


if __name__ == '__main__':
    main()
