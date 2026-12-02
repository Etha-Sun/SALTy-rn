#!/usr/bin/env python3
# usage: coqrun.py out.txt file.v ns=dir ...   (coqc with the QCP Coq flags + extra -Q ns dir; stdout -> out.txt)
import json, os, subprocess, sys
cfg = json.load(open(os.environ['QCP_COQ_FLAGS']))
flags = cfg['flags'][2:]
for p in sys.argv[3:]:
    ns, d = p.split('=')
    flags += ['-Q', d, ns]
r = subprocess.run(['coqc'] + flags + [sys.argv[2]], cwd=cfg['cwd'], capture_output=True, text=True)
open(sys.argv[1], 'w').write(r.stdout)
sys.stderr.write(r.stderr[-3000:])
sys.exit(r.returncode)
