#!/usr/bin/env python3
"""xcB_stmt.py <lemma>... : print the Lemma statement + generated proof of the generated files in scratch/xcB"""
import sys, os
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for w in sys.argv[1:]:
    t = open(os.path.join(HERE, 'scratch/xcB', 'XCL_xc_%s.v' % w)).read()
    i = t.index('Lemma ')
    print('=====', w); print(t[i:][:3000]); print()
