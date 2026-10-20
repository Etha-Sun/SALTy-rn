#!/usr/bin/env python3
"""Bounded, isolated word-lane implementation checks; never an admission runner."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MODEL = HERE.parents[1] / 'f16-native32-fabs-v1'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('work', type=Path)
    parser.add_argument('--scope', choices=['all', 'codec', 'words', 'connections', 'controls', 'raw'], default='all')
    parser.add_argument('--name', default='local01')
    parser.add_argument('--wp-par', type=int, default=64)
    parser.add_argument('--admin-timeout', type=int, default=600)
    parser.add_argument('--prepare-only', action='store_true')
    args = parser.parse_args()
    if not 1 <= args.wp_par <= 128 or not 30 <= args.admin_timeout <= 1800:
        raise ValueError('Out of bounded scope')
    work = args.work.resolve()
    if not work.is_relative_to(Path('/tmp')) or work.exists():
        raise ValueError('Use a fresh /tmp directory')
    case = json.loads((HERE / 'case-lock.json').read_text())['files']
    model = json.loads((MODEL / 'float_model_lock.json').read_text())['files']
    inputs = {str(HERE / p): h for p, h in case.items()}
    inputs.update(model)
    inputs[str(MODEL / 'float_model_lock.json')] = sha(MODEL / 'float_model_lock.json')
    inputs[str(Path(__file__).resolve())] = sha(__file__)
    if any(sha(p) != h for p, h in inputs.items()):
        raise RuntimeError('Pinned input drift')
    work.mkdir()
    for p in (HERE / 'case').iterdir():
        if p.is_file():
            shutil.copyfile(p, work / p.name)
    for p in ['neon.c', 'rvv.c', 'spec.h']:
        if sha(work / p) != sha(HERE / 'original' / p):
            raise RuntimeError('Kernel/public spec changed')
    print(json.dumps({'prepared': str(work), 'model_inputs': len(model), 'kernel_C_and_public_spec_byte_identical': True}), flush=True)
    if args.prepare_only:
        return
    scopes = {
        'codec': ['wl_decode', 'wl_encode_value', 'wl_repr_decode_inverse', 'wl_repr_congruence',
                  'wl_nonnan_unique', 'wl_roundtrip', 'wl_abs_word'],
        'words': ['wl_load_word', 'vld1q_f32', '__riscv_vle32_v_f32m8',
                  'vreinterpretq_u32_f32', 'vreinterpretq_f32_u32',
                  '__riscv_vreinterpret_v_f32m8_u32m8', '__riscv_vreinterpret_v_u32m8_f32m8',
                  'vabsq_f32', '__riscv_vfabs_v_f32m8'],
        'connections': ['wl_neon_connection', 'wl_rvv_connection'],
        'controls': ['control_raw_nan_sign', 'control_raw_load_nan_sign', 'control_negative_zero', 'control_positive_inf',
                     'control_canonical_nan', 'wrong_false', 'wrong_nan_inverse'],
    }
    if args.scope=='raw':
        functions=['wl_load_word','vld1q_f32','__riscv_vle32_v_f32m8',
                   'vreinterpretq_u32_f32','vreinterpretq_f32_u32',
                   '__riscv_vreinterpret_v_f32m8_u32m8','__riscv_vreinterpret_v_u32m8_f32m8',
                   'wl_neon_connection','wl_rvv_connection',
                   'control_raw_nan_sign','control_raw_load_nan_sign','wrong_false']
    else:
        functions = sum(scopes.values(), []) if args.scope == 'all' else scopes[args.scope]
    output = HERE / 'diagnostics' / args.name
    output.mkdir(parents=True, exist_ok=False)
    command = [sys.executable, str(MODEL / 'frama-c.py'), '-machdep', 'gcc_x86_64',
               '-wp', '-wp-rte', '-wp-model', 'Bytes', '-warn-special-float', 'none',
               '-wp-prover', 'tip,z3,cvc5', '-wp-timeout', '30', '-wp-memlimit', '1024',
               '-wp-par', str(args.wp_par), '-wp-auto-depth', '12', '-wp-cache', 'none',
               '-wp-report-json', str(work / 'raw.json'), '-wp-session', str(work / '.session'),
               '-wp-fct', ','.join(functions), str(work / 'prototype.c')]
    launcher = ['bwrap', '--ro-bind', '/', '/', '--bind', '/tmp', '/tmp', '--dev', '/dev',
                '--proc', '/proc', '--unshare-net', '--chdir', str(work), *command]
    (output / 'command.json').write_text(json.dumps(launcher, indent=2) + '\n')
    (output / 'inputs.json').write_text(json.dumps(inputs, indent=2) + '\n')
    start = time.monotonic()
    with (output / 'stdout.log').open('w') as log:
        process = subprocess.Popen(launcher, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=args.admin_timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            code = 124
    rows = json.loads((work / 'raw.json').read_text()) if (work / 'raw.json').exists() else []
    if rows:
        shutil.copyfile(work / 'raw.json', output / 'raw.json')
    pending = [r for r in rows if not r['passed']]
    log = (output / 'stdout.log').read_text()
    errors = [e for e in ['User Error', 'Why3 Error', 'Operation not permitted', 'Unknown prover',
                        'Typing error', 'Internal Error', 'unbound variable', '[Failed]',
                        'Export Error', 'export error', 'IPC error', 'Connection refused'] if e in log]
    negatives = {'wrong_false', 'wrong_nan_inverse'} if args.scope in {'all', 'controls'} else (
        {'wrong_false'} if args.scope=='raw' else set())
    allowed_pending = {(f,f+'_ensures') for f in negatives}
    bad_positive = [r for r in pending if (r['function'],r['property']) not in allowed_pending]
    failed_negative = [f for f in negatives if len([r for r in pending
                       if (r['function'],r['property'])==(f,f+'_ensures')]) != 1]
    bad_negative_verdicts = [r for r in pending if (r['function'],r['property']) in allowed_pending
                            and r.get('verdict') not in {'unknown', 'timeout'}]
    unchanged = all(sha(p) == h for p, h in inputs.items())
    result = {'scope': args.scope, 'implementation': 'new uint32 word-lane shim variant',
              'model': str(MODEL), 'exit': code, 'seconds': round(time.monotonic()-start, 3),
              'passed': len(rows)-len(pending), 'total': len(rows), 'pending': pending,
              'expected_negative_functions': sorted(negatives), 'unexpected_pending': bad_positive,
              'allowed_pending_properties': sorted([list(p) for p in allowed_pending]),
              'negative_controls_that_did_not_fail': failed_negative, 'execution_errors': errors,
              'negative_controls_with_bad_verdict': bad_negative_verdicts,
              'inputs_unchanged': unchanged, 'ordinary_kernel_C_and_public_spec_byte_identical': True,
              'whole_kernel_proved': False, 'original_shim_proved': False,
              'original_kernel_vc_net_closed': 0,
              'scope_accepted': code == 0 and bool(rows) and not errors and unchanged
                                and not bad_positive and not failed_negative and not bad_negative_verdicts}
    (output / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result['scope_accepted'] else 1)

if __name__ == '__main__':
    main()
