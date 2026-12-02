"""run_qcp.py <unit stem> [timeout] [lines]: gcc -E the unit, run QCP (strategies from slp/ with an absolute path), print the end of the log"""
import subprocess
import sys
from pathlib import Path

d = Path(__file__).resolve().parent
stem = sys.argv[1]
tmo = sys.argv[2] if len(sys.argv) > 2 else '900'
n = int(sys.argv[3]) if len(sys.argv) > 3 else 25
r = subprocess.run(['gcc', '-E', '-P', '-CC', '-nostdinc', stem + '.c', '-o', stem + '_exp.c'], cwd=d, capture_output=True, text=True)
if r.returncode:
    print('gcc failed', r.stderr[-500:])
    sys.exit(1)
(d / ('gen_' + stem)).mkdir(exist_ok=True)
slp = d / 'slp'
cmd = ['timeout', tmo, '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh', 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
       '--input-file=%s_exp.c' % stem, '--coq-output-dir=gen_' + stem, '--coq-logic-path=XtAvxU_' + stem]
if slp.exists():
    cmd += ['-slp', str(slp), 'XtP']
r = subprocess.run(cmd, cwd=d, capture_output=True, text=True)
lines = [l for l in (r.stdout + r.stderr).splitlines() if not l.startswith(('Start to parse', 'File Path', 'Finish parsing'))]
(d / ('qcp_%s.log' % stem)).write_text(r.stdout + r.stderr)
print('rc', r.returncode)
print('\n'.join(l[:300] for l in lines[-n:]))
