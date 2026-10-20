"""Bounded modular body/connection diagnostics. Complete is always false here."""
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
ROOT = HERE.parents[3]
CASE = HERE / 'case'
PREPARED = CASE / '.build/prepare01'
ANNOTATED = PREPARED / 'annotated'
mode, name = sys.argv[1:3]
if not re.fullmatch(r'[A-Za-z0-9_-]+', name):
    raise RuntimeError('Unsafe run name')
OUT = HERE / 'diagnostics' / name
OUT.mkdir(parents=True, exist_ok=False)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


manifest = json.loads((CASE / 'frozen.json').read_text())
guard = json.loads((PREPARED / 'guard.json').read_text())
assert sha(CASE / 'frozen.json') == guard['frozen_sha256']
snapshot = dict(json.loads((HERE / 'model-lock.json').read_text())['files'])
for path in (HERE / 'model-lock.json', CASE / 'frozen.json', Path(__file__), HERE / 'review/contract-domain-map.json', HERE / 'review/guard-negative-probes.json'):
    snapshot[str(path.resolve())] = sha(path)
for info in manifest['files'].values():
    snapshot[str(ROOT / info['path'])] = info['sha256']
for patch in manifest['proof_patches']:
    snapshot[str(ROOT / patch)] = guard['proof'][patch]
for file, digest in guard['generated'].items():
    snapshot[str(ANNOTATED / file)] = digest
for path, digest in snapshot.items():
    if sha(Path(path)) != digest:
        raise RuntimeError('Input changed: ' + path)
command = [str(HERE / 'frama_c.py'), '-wp-why3-config', manifest['wp_why3_config'],
           '-wp-no-why3-detect', '-machdep', 'gcc_x86_64', '-wp', '-wp-rte',
           '-wp-par', '64', '-wp-prover', 'tip,cvc5,z3', '-wp-timeout', '30',
           '-wp-memlimit', '1024', '-wp-cache', 'none', '-wp-model', 'Typed+raw',
           '-wp-share', manifest['wp_share'], '-wp-session', str(OUT / 'session'),
           '-wp-report-json', str(OUT / 'raw.json')]
budget = 900
if mode == 'controls':
    unit = OUT / 'control.c'
    unit.write_text('#include ' + json.dumps(str(ANNOTATED / 'unit.c')) + '\n'
                    '/*@ assigns \\nothing; ensures \\true; */\n'
                    'void modular_true(void) {}\n'
                    '/*@ assigns \\nothing; ensures \\false; */\n'
                    'void modular_false(void) {}\n')
    snapshot[str(unit)] = sha(unit)
    command += ['-wp-fct', 'modular_true,modular_false', str(unit)]
    budget = 180
elif mode == 'rvv-core':
    command[command.index('-wp-prover')+1]='tip'
    props = json.loads((HERE / 'selected-properties.json').read_text())
    snapshot[str(HERE / 'selected-properties.json')] = sha(HERE / 'selected-properties.json')
    command += ['-wp-fct', 'test_rvv', '-wp-prop', ','.join(props), '-wp-print', 'unit.c']
elif mode == 'helpers':
    command += ['-wp-fct', 'proof_transpose_algebra,proof_transpose_subrange', '-wp-print', 'unit.c']
elif mode == 'pointer-core':
    command[command.index('-wp-prover')+1]='tip'
    command += ['-wp-auto-depth','64']
    props=json.loads((HERE/'pointer-properties.json').read_text())
    snapshot[str(HERE/'pointer-properties.json')]=sha(HERE/'pointer-properties.json')
    command += ['-wp-fct','test_rvv','-wp-prop',','.join(props),'-wp-print','unit.c']
elif mode == 'connections':
    props = ['mod_width', 'mod_height', 'mod_input_stride', 'mod_output_stride',
             'mod_input_row', 'mod_output_row', 'mod_input_extent', 'mod_output_extent',
             'mod_input_memory', 'mod_output_memory', 'mod_separated']
    command += ['-wp-fct', 'equivalent', '-wp-prop', ','.join(props), '-wp-print', 'unit.c']
elif mode == 'rvv-body':
    command += ['-wp-fct', 'test_rvv', 'unit.c']
elif mode == 'caller':
    command += ['-wp-fct', 'equivalent', 'unit.c']
else:
    raise RuntimeError('Expected controls, rvv-core, connections, rvv-body or caller')
(OUT / 'command.json').write_text(json.dumps(command, indent=2) + '\n')
(OUT / 'inputs.json').write_text(json.dumps(snapshot, indent=2) + '\n')
started = time.monotonic()
exhausted = False
with (OUT / 'run.log').open('w') as log:
    process = subprocess.Popen(command, cwd=ANNOTATED, stdout=log,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        code = process.wait(timeout=budget)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGTERM)
        process.wait(timeout=10)
        code, exhausted = 124, True
raw = json.loads((OUT / 'raw.json').read_text()) if (OUT / 'raw.json').exists() else []
errors = re.findall(r'Why3 Error|Operation not permitted|Unix\.Unix_error|unbound variable|not yet implemented|Unknown prover|Fatal error|typing error|syntax error|anomaly', (OUT / 'run.log').read_text(), re.I)
result = {'scope': 'Modular ' + mode + ' only; actual kernel body, helper and caller debt remains outside selected scope',
          'mode': mode, 'exit': code, 'elapsed_seconds': round(time.monotonic()-started, 3),
          'budget_seconds': budget, 'budget_exhausted': exhausted, 'raw_present': bool(raw),
          'raw_obligations': {'passed': sum(bool(g['passed']) for g in raw), 'total': len(raw)},
          'pending': [g for g in raw if not g['passed']], 'execution_errors': sorted(set(errors)),
          'inputs_unchanged': all(sha(Path(p)) == h for p, h in snapshot.items()),
          'complete': False, 'admitted': False, 'ordinary_c_variant': True, 'original_kernel_result': False}
if mode == 'controls':
    positive = [g for g in raw if g.get('function') == 'modular_true' and g['property'].endswith('_ensures')]
    negative = [g for g in raw if g.get('function') == 'modular_false' and g['property'].endswith('_ensures')]
    result['accepted'] = (code == 0 and len(positive) == len(negative) == 1
                          and positive[0]['passed'] and not negative[0]['passed']
                          and negative[0].get('verdict') != 'failed'
                          and not errors and result['inputs_unchanged'])
(OUT / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result))
raise SystemExit(code)
