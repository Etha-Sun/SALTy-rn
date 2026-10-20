"""Bounded original-model transpose diagnostics; never an admission checker."""
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
case_name, mode, name = sys.argv[1:4]
if not all(re.fullmatch(r'[A-Za-z0-9_-]+', value) for value in (case_name, name)):
    raise RuntimeError('Unsafe case/run name')
CASE = HERE / case_name
ENV = json.loads((HERE / 'environment.json').read_text())
OUT = CASE / 'logs' / name
OUT.mkdir(parents=True, exist_ok=False)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


runtime_lock = Path(ENV['runtime_lock'])
old_root = runtime_lock.parents[3]
snapshot = {str(Path(p) if Path(p).is_absolute() else old_root / p): h
            for p, h in json.loads(runtime_lock.read_text())['files'].items()}
for p in (Path(__file__).resolve(), HERE / 'environment.json', runtime_lock, CASE / 'proof.patch', CASE / 'sourceguard.json'):
    snapshot[str(p)] = sha(p)
for p in (CASE / 'annotated').iterdir():
    if p.is_file():
        snapshot[str(p)] = sha(p)
for p, digest in snapshot.items():
    if sha(Path(p)) != digest:
        raise RuntimeError('Frozen input changed: ' + p)
command = [ENV['frontend'], '-wp-why3-config', ENV['why3_config'], '-wp-no-why3-detect',
           '-machdep', 'gcc_x86_64', '-inline-calls', 'test_neon,test_rvv',
           '-inline-stmt-contracts', '-remove-inlined', 'test_neon,test_rvv',
           '-wp', '-wp-rte', '-wp-par', '24', '-wp-prover', 'tip,cvc5,z3',
           '-wp-timeout', '30', '-wp-memlimit', '1024', '-wp-cache', 'none',
           '-wp-session', str(OUT / 'session'), '-wp-report-json', str(OUT / 'raw.json'),
           '-wp-model', 'Typed+raw', '-wp-share', ENV['share']]
if mode == 'formula':
    command[command.index('-wp-prover') + 1] = 'none'
    command += ['-wp-fct', 'equivalent', '-wp-prop', 'integration_transpose_row', '-wp-print', 'unit.c']
    budget = 180
elif mode == 'controls':
    command += ['-wp-fct', 'transpose_true,transpose_false', 'control.c']
    budget = 180
elif mode == 'selected':
    prop_file = CASE / 'selected-properties.json'
    snapshot[str(prop_file)] = sha(prop_file)
    props = ','.join(json.loads(prop_file.read_text()))
    command += ['-wp-prop', props, '-wp-print', 'unit.c']
    budget = 600
else:
    raise RuntimeError('Expected formula, controls or selected')
(OUT / 'command.json').write_text(json.dumps(command, indent=2) + '\n')
(OUT / 'inputs.json').write_text(json.dumps(snapshot, indent=2) + '\n')
started = time.monotonic()
exhausted = False
with (OUT / 'run.log').open('w') as log:
    process = subprocess.Popen(command, cwd=CASE / 'annotated', stdout=log,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        code = process.wait(timeout=budget)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGTERM)
        process.wait(timeout=10)
        code, exhausted = 124, True
raw = json.loads((OUT / 'raw.json').read_text()) if (OUT / 'raw.json').exists() else []
result = {'mode': mode, 'case': case_name, 'exit': code,
          'budget_seconds': budget, 'elapsed_seconds': round(time.monotonic()-started, 3),
          'budget_exhausted': exhausted, 'raw_present': bool(raw),
          'raw_obligations': {'passed': sum(bool(g['passed']) for g in raw), 'total': len(raw)},
          'pending': [g for g in raw if not g['passed']],
          'inputs_unchanged': all(sha(Path(p)) == h for p, h in snapshot.items()),
          'scope': 'Formula export only' if mode == 'formula' else 'Selected original-model transpose diagnostics; not full closure'}
if mode == 'controls':
    positive = [g for g in raw if g.get('function') == 'transpose_true' and g['property'].endswith('_ensures')]
    negative = [g for g in raw if g.get('function') == 'transpose_false' and g['property'].endswith('_ensures')]
    errors = re.findall(r'Why3 Error|Operation not permitted|Unix\.Unix_error|unbound variable|not yet implemented|Unknown prover|Fatal error|typing error|syntax error|anomaly', (OUT / 'run.log').read_text(), re.I)
    result['execution_errors'] = sorted(set(errors))
    result['accepted'] = (code == 0 and len(positive) == len(negative) == 1
                          and positive[0]['passed'] and not negative[0]['passed']
                          and negative[0].get('verdict') != 'failed'
                          and result['inputs_unchanged'] and not errors)
(OUT / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result))
raise SystemExit(code)
