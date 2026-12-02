#!/usr/bin/env python3
"""xcB_edit.py <file> <oldfile> <newfile> : replace the exact text of oldfile by newfile's text in file (must occur once)"""
import sys
f, o, n = sys.argv[1:4]
t = open(f).read(); a = open(o).read().rstrip('\n'); b = open(n).read().rstrip('\n')
assert t.count(a) == 1, t.count(a)
open(f, 'w').write(t.replace(a, b))
