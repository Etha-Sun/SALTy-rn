"""Check the five actual f16 reinterpret bodies, with exact original private contracts."""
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
if scope not in {'six', 'context', 'codec'}:
    raise ValueError('Expected six, context or codec')
out = HERE / 'diagnostics' / name
out.mkdir(parents=True, exist_ok=False)
guard = json.loads((HERE / 'candidate-source-guard.json').read_text())
source = Path(guard['annotated'])
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
inputs = dict(json.loads((HERE / 'float_model_lock.json').read_text())['files'])
inputs.update({str(p): sha(p) for p in source.iterdir() if p.is_file()})
inputs.update({str(p): sha(p) for p in [Path(__file__).resolve(), HERE / 'candidate-source-guard.json',
              HERE / 'candidate/frozen.json', HERE / 'candidate/proof.patch', HERE / 'float_model_lock.json']})
if any(sha(Path(p)) != h for p, h in inputs.items()):
    raise RuntimeError('Input drift')
unit = source / 'unit.c'
if scope == 'six':
    functions = 'vaddq_f32,vmulq_f32,vabsq_f32,__riscv_vfadd_vv_f32m8,__riscv_vfmul_vf_f32m8,__riscv_vfabs_v_f32m8'
elif scope == 'codec':
    functions = 'vreinterpret_u32_u16,vreinterpretq_u32_f32,vreinterpretq_f32_u32,__riscv_vreinterpret_v_f32m8_u32m8,__riscv_vreinterpret_v_u32m8_f32m8'
else:
    unit = out / 'controls.c'
    unit.write_text('#include "' + str(source / 'unit.c') + '"\n#include "' + str(HERE / 'controls-fabs.c') + '"\n')
    inputs[str(unit)] = sha(unit)
    functions = 'control_fabs_zero,control_fabs_negative_zero,control_fabs_positive_zero,control_fabs_finite,control_fabs_infinite,control_fabs_nan,control_native_abs,control_true,wrong_false,wrong_fabs_zero_sign,wrong_fabs_negative_one,wrong_fabs_finite_nan'
command = [sys.executable, str(HERE / 'frama-c.py'), '-machdep', 'gcc_x86_64',
           '-inline-calls', 'test_neon,test_rvv', '-inline-stmt-contracts', '-remove-inlined', 'test_neon,test_rvv',
           '-wp', '-wp-rte', '-wp-model', 'Bytes', '-warn-special-float', 'none',
           '-wp-prover', 'tip,z3,cvc5', '-wp-timeout', '30', '-wp-memlimit', '1024',
           '-wp-par', '64', '-wp-auto-depth', '12', '-wp-cache', 'none',
           '-wp-report-json', str(out / 'raw.json'), '-wp-session', str(out / '.session'),
           '-wp-fct', functions, str(unit)]
(out / 'command.json').write_text(json.dumps(command, indent=2) + '\n')
(out / 'inputs.json').write_text(json.dumps(inputs, indent=2) + '\n')
start = time.monotonic()
with (out / 'stdout.log').open('w') as log:
    process = subprocess.Popen(command, cwd=source, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    try:
        code = process.wait(timeout=600)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGTERM)
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
        code = 124
rows = json.loads((out / 'raw.json').read_text()) if (out / 'raw.json').exists() else []
pending = [r for r in rows if not r['passed']]
log = (out / 'stdout.log').read_text()
errors = [s for s in ['User Error', 'Why3 Error', 'Operation not permitted', 'Unknown prover', 'Typing error',
                      'Internal Error', 'unbound variable'] if s in log]
status = {'scope': scope, 'exit': code, 'seconds': round(time.monotonic() - start, 3),
          'passed': len(rows) - len(pending), 'total': len(rows), 'pending': pending,
          'execution_errors': errors, 'inputs_unchanged': all(sha(Path(p)) == h for p, h in inputs.items()),
          'whole_kernel_proved': False, 'model': 'Independent native32 Bytes plus external IEC fabs contract'}
if scope == 'context':
    expected = {'wrong_false', 'wrong_fabs_zero_sign', 'wrong_fabs_negative_one', 'wrong_fabs_finite_nan'}
    status['controls_accepted'] = code == 0 and not errors and status['inputs_unchanged'] and len(pending) == 4 and {
        r['function'] for r in pending} == expected and all(r['verdict'] in {'unknown', 'timeout'} for r in pending)
(out / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
print(json.dumps(status, indent=2))
