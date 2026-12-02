#!/usr/bin/env python3
"""xc_cycle.py <outdir> [--timeout S] [--only SUBSTR]... : regenerate (xcheck_gen.py), recompile the library (Xtac, XFloat, ...), compile
all XCL files, and print a compact failure list.  Stale status.json entries of regenerated files are overwritten."""
import sys, os, subprocess, json
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
d = os.path.abspath(sys.argv[1])
rest = sys.argv[2:]
py = sys.executable
r = subprocess.run([py, os.path.join(HERE, 'lib/x86/xcheck/xcheck_gen.py'), os.path.join(HERE, 'inventory.json'), d], capture_output=True, text=True)
print(r.stdout.split('\n')[0])
if r.returncode:
    print(r.stdout[-2000:], r.stderr[-2000:]); sys.exit(1)
r = subprocess.run([py, os.path.join(HERE, 'tools/xc_run.py'), d, '--lib', '--only', 'NOMATCH'], capture_output=True, text=True)
if r.returncode:
    print(r.stdout[-3000:], r.stderr[-3000:]); sys.exit(1)
sp = os.path.join(d, 'status.json')
if os.path.exists(sp) and '--only' not in rest:
    os.rename(sp, sp + '.prev')
r = subprocess.run([py, os.path.join(HERE, 'tools/xc_run.py'), d] + rest, capture_output=True, text=True)
lines = r.stdout.split('\n')
print(lines[0])
for l in lines[1:]:
    if l.startswith('FAIL'):
        parts = l.split(' ', 3)
        msg = parts[3] if len(parts) > 3 else ''
        i = msg.find('Error')
        print('FAIL', parts[1], parts[2], msg[i:i + 110] if i >= 0 else msg[-110:])
