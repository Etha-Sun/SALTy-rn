#!/usr/bin/env python3
import sys, os, subprocess
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
d = sys.argv[1]
names = sys.argv[2:]
def one(n):
    r = subprocess.run(['python3', os.path.join(HERE, 'tools', 'xcA_show.py'), d, n, '6000'], capture_output=True, text=True)
    open(os.path.join(d, 'goal_%s.txt' % n), 'w').write(r.stdout + r.stderr)
    return n
with ThreadPoolExecutor(8) as ex:
    for n in ex.map(one, names): print(n, flush=True)
