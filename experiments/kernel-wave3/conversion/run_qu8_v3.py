"""Bounded proof diagnostics. This is not a replacement admission checker."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
CASE = ROOT / 'qu8-f32-vcvt-v3'
MODEL = ROOT / 'model-typed-plus-v2'
OLD = Path('/srv/home/yuechunsun/tools/lean/build/shim-c/experiments/shim-c-v2')

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

mode, name = sys.argv[1:3]
out = CASE / 'logs' / name
out.mkdir(parents=True, exist_ok=False)
snapshot = dict(json.loads((MODEL / 'model-lock.json').read_text())['files'])
parent_lock = OLD / 'handoff-model-front/float_model_lock.json'
for path, digest in json.loads(parent_lock.read_text())['files'].items():
    source = Path(path) if Path(path).is_absolute() else OLD.parents[1] / path
    snapshot[str(source)] = digest
snapshot[str(parent_lock)] = sha(parent_lock)
snapshot[str(Path(__file__).resolve())] = sha(Path(__file__).resolve())
snapshot.update({str(p): sha(p) for p in (CASE / 'annotated').glob('*') if p.is_file()})
for path, digest in snapshot.items():
    if sha(Path(path)) != digest:
        raise RuntimeError('Input changed: ' + path)
command = [str(MODEL / 'frama-c.py'),
           '-wp-why3-config', str(MODEL / 'why3.conf'), '-wp-no-why3-detect',
           '-machdep', 'gcc_x86_64', '-inline-calls', 'test_neon,test_rvv',
           '-inline-stmt-contracts', '-remove-inlined', 'test_neon,test_rvv',
           '-wp', '-wp-rte', '-wp-par', '24', '-wp-prover', 'tip,cvc5,z3',
           '-wp-timeout', '30', '-wp-memlimit', '1024', '-wp-cache', 'none',
           '-wp-session', str(out / 'session'),
           '-wp-report-json', str(out / 'raw.json'),
           '-wp-model', 'Typed+float', '-warn-special-float', 'none',
           '-wp-driver', 'integer.driver', '-wp-share', str(MODEL / '.build/wp-share')]
if mode == 'controls':
    command += ['-wp-fct', 'correct_nan,wrong_nan,wrong_false,correct_mod,shim_control_true', 'control01.c']
    budget = 180
elif mode == 'memory':
    command += ['-wp-prop', 'qu8_final_memory_prefix,qu8_final_memory_point', '-wp-print', 'unit.c']
    budget = 180
elif mode == 'selected':
    props = ('qu8_final_memory_prefix,qu8_final_memory_point,qu8_rvv_prefix,qu8_rvv_result,qu8_rvv_centered,qu8_rvv_converted,'
             'qu8_neon_high_prefix,qu8_tail2_values,qu8_tail1_values,'
             'qu8_neon_high_point,qu8_rvv_point,output_same,equal,@lemma,'
             'qu8_tail_after4_index,qu8_tail_after4_values,qu8_tail_after2_index,'
             'qu8_center_prefix,qu8_center_nonmin,qu8_center_modular,qu8_center_signed,'
             'qu8_center_lane,qu8_center_lemma_point,qu8_loaded_point,qu8_extended_point,'
             'qu8_modular_point,qu8_signed_point,qu8_converted_prefix,'
             'qu8_center_source_point,qu8_convert_source_point,qu8_converted_point,'
             'qu8_lane_index_lower,qu8_lane_index_upper,qu8_lane_base_exact,qu8_lane_index_exact,'
             'qu8_transport_result,qu8_transport_same,qu8_transport_value,qu8_tail1_index')
    command += ['-wp-prop', props, '-wp-print', 'unit.c']
    budget = 600
elif mode == 'full':
    command += ['unit.c']
    budget = 1800
else:
    raise RuntimeError('Expected controls, selected or full')
(out / 'command.json').write_text(json.dumps(command, indent=2) + '\n')
(out / 'inputs.json').write_text(json.dumps(snapshot, indent=2) + '\n')
started = time.monotonic()
timed_out = False
with (out / 'run.log').open('w') as log:
    process = subprocess.Popen(command, cwd=CASE / 'annotated', stdout=log,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        code = process.wait(timeout=budget)
    except subprocess.TimeoutExpired:
        import signal
        os.killpg(process.pid, signal.SIGTERM)
        process.wait(timeout=10)
        code, timed_out = 124, True
raw = json.loads((out / 'raw.json').read_text()) if (out / 'raw.json').exists() else []
result = {'mode': mode, 'exit': code, 'budget_seconds': budget,
          'elapsed_seconds': round(time.monotonic() - started, 3),
          'budget_exhausted': timed_out, 'raw_present': bool(raw),
          'raw_obligations': {'passed': sum(bool(g['passed']) for g in raw), 'total': len(raw)},
          'pending': [g for g in raw if not g['passed']],
          'inputs_unchanged': all(sha(Path(p)) == h for p, h in snapshot.items()),
          'scope': 'Fresh independent Typed+plus diagnostic; no admission or full closure claim.'}
(out / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result))
