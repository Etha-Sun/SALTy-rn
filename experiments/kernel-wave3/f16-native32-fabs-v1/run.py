"""Bounded fresh qualification of the new combination, no inherited proof counts."""
from pathlib import Path
import hashlib
import json
import os
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
scope, name = sys.argv[1:3]
if scope not in {'codec', 'fabs'}:
    raise ValueError('Expected codec or fabs')
out = HERE / 'diagnostics' / name
out.mkdir(parents=True, exist_ok=False)
source = HERE / ('controls-codec.c' if scope == 'codec' else 'controls-fabs.c')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
lock = json.loads((HERE / 'model-lock.json').read_text())
inputs = dict(lock['files'])
inputs.update({str(p): sha(p) for p in [Path(__file__).resolve(), HERE / 'model-lock.json', source]})
if any(sha(Path(p)) != h for p, h in inputs.items()):
    raise RuntimeError('Pre-run input drift')
command = [sys.executable, str(HERE / 'frama-c.py'), '-machdep', 'gcc_x86_64',
           '-wp', '-wp-rte', '-wp-model', 'Bytes', '-warn-special-float', 'none',
           '-wp-prover', 'tip,z3,cvc5', '-wp-timeout', '30', '-wp-memlimit', '1024',
           '-wp-par', '64', '-wp-auto-depth', '12', '-wp-cache', 'none',
           '-wp-report-json', str(out / 'raw.json'), '-wp-session', str(out / '.session'), str(source)]
(out / 'command.json').write_text(json.dumps(command, indent=2) + '\n')
(out / 'inputs.json').write_text(json.dumps(inputs, indent=2) + '\n')
start = time.monotonic()
with (out / 'stdout.log').open('w') as log:
    process = subprocess.Popen(command, cwd=HERE, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    try:
        code = process.wait(timeout=180)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGTERM)
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
        code = 124
raw = json.loads((out / 'raw.json').read_text()) if (out / 'raw.json').exists() else []
pending = [r for r in raw if not r['passed']]
expected = {'control_false'} if scope == 'codec' else {
    'wrong_false', 'wrong_fabs_zero_sign', 'wrong_fabs_negative_one', 'wrong_fabs_finite_nan'}
text = (out / 'stdout.log').read_text()
errors = [s for s in ['User Error', 'Why3 Error', 'Operation not permitted', 'Unknown prover',
                      'Typing error', 'Internal Error', 'unbound variable'] if s in text]
unchanged = all(sha(Path(p)) == h for p, h in inputs.items())
negative_ok = len(pending) == len(expected) and {r['function'] for r in pending} == expected and all(
    r.get('verdict') in {'timeout', 'unknown'} for r in pending)
status = {'scope': scope, 'exit': code, 'seconds': round(time.monotonic() - start, 3),
          'passed': len(raw) - len(pending), 'total': len(raw), 'pending': pending,
          'execution_errors': errors, 'inputs_unchanged': unchanged,
          'controls_accepted': code == 0 and bool(raw) and negative_ok and not errors and unchanged,
          'qualification': 'Rejection tests only; not model consistency or kernel correctness.'}
(out / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
print(json.dumps(status, indent=2))
