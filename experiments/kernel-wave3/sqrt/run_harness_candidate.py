"""Run one bounded scope on the pinned, reproducibly rebuilt partial candidate."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import signal
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
STORE = 'vst1q_f32,vst1_f32,vst1_lane_f32,__riscv_vse32_v_f32m8'
HELPERS = ('f32_sqrt,vsqrtq_f32,__riscv_vfsqrt_v_f32m8,float_bits,bits_float,'
           'proof_sqrt_magnitude_mod,proof_sqrt_sign_bit,proof_sqrt_word_zero,proof_sqrt_word_sign,'
           'proof_sqrt_word_nan,proof_sqrt_word_inf,proof_sqrt_point,proof_sqrt_transport,'
           'proof_sqrt_join,proof_sqrt4_input,proof_sqrt2_input,proof_sqrtvl_input,proof_sqrt_prefix_extend')
NATIVE = 'f32_sqrt,proof_sqrt_magnitude_mod,proof_sqrt_word_zero,proof_sqrt_word_sign,proof_sqrt_word_nan,proof_sqrt_word_inf,proof_sqrt_sign_bit,proof_sqrt_double_cast,proof_sqrt_double_square,proof_sqrt_search_initial,proof_sqrt_search_square,proof_sqrt_search_upper,bits_float,float_bits'
CLOSURE = ','.join(dict.fromkeys((HELPERS + ',' + NATIVE + ',' + STORE + ',equivalent,vld1q_f32,vget_low_f32,vget_high_f32,__riscv_vle32_v_f32m8,__riscv_vsetvl_e32m8,proof_f32_tail_bits,proof_float_join').split(',')))
CALLERS = 'sqrt4_source,sqrt_point_source,sqrt2_source,sqrt_neon4_values,sqrt_neon2_values,sqrt_tail0_value,sqrt_tail2_value'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--build', required=True)
parser.add_argument('--name', required=True)
parser.add_argument('--scope', choices=['stores', 'globals', 'controls', 'helpers', 'callers', 'main', 'native', 'closure', 'inventory', 'vl-helper', 'vl-caller', 'frame', 'tail', 'tail-helper', 'prefix', 'prefix-helper', 'new-main', 'new-helpers', 'strict', 'harness'], required=True)
parser.add_argument('--budget', type=int, default=600)
parser.add_argument('--already-in-bwrap', action='store_true', help='Use the explicit outer bwrap launcher; preserve it in the external execution record.')
parser.add_argument('--par', type=int, default=16)
args = parser.parse_args()
if not all(re.fullmatch(r'[A-Za-z0-9_-]+', x) for x in [args.build, args.name]):
    raise ValueError('Unsafe build or run name')
source = HERE / '.build/candidates' / args.build / 'annotated'
lock = json.loads((HERE / 'candidate-harness-v38/input-lock.json').read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
before = {p.name: sha(p) for p in source.iterdir() if p.is_file()}
if before != lock['annotated_sha256']:
    raise RuntimeError('Source differs from pinned candidate')
model = HERE / 'model-native32-direct'
if sha(model / 'float_model_lock.json') != lock['model_lock_sha256']:
    raise RuntimeError('Model lock changed')
def audit_model():
    pinned = json.loads((model / 'float_model_lock.json').read_text())['files']
    mismatches = [p for p, digest in pinned.items()
                  if not Path(p).is_file() or sha(Path(p)) != digest]
    return {'checked_files': len(pinned), 'mismatches': mismatches,
            'lock_sha256': sha(model / 'float_model_lock.json'),
            'all_files_match': not mismatches}

model_before = audit_model()
if not model_before['all_files_match']:
    raise RuntimeError('Actual pinned model files changed: ' + repr(model_before['mismatches']))
out = HERE / 'diagnostics' / args.name
out.mkdir(parents=True, exist_ok=False)
unit = source / 'unit.c'
functions = None
properties = None
if args.scope == 'controls':
    unit = out / 'controls.c'
    unit.write_text('#include "' + str(source / 'unit.c') + '"\n'
                    '/*@ assigns \\nothing; ensures \\true; */\nvoid sqrt_context_true(void) {}\n'
                    '/*@ assigns \\nothing; ensures \\false; */\nvoid sqrt_context_false(void) {}\n'
                    '/*@ assigns \\nothing; ensures same_value(a,b); */\n'
                    'void sqrt_context_arbitrary_equal(float a,float b) {}\n')
    functions = 'sqrt_context_true,sqrt_context_false,sqrt_context_arbitrary_equal'
elif args.scope == 'globals':
    properties = '@lemma'
elif args.scope == 'stores':
    functions = STORE
elif args.scope == 'helpers':
    functions = HELPERS
elif args.scope == 'native':
    functions = NATIVE
elif args.scope in {'closure', 'inventory'}:
    functions = CLOSURE
elif args.scope == 'harness':
    functions, properties = 'equivalent', 'sqrt_harness_all'
elif args.scope == 'strict':
    functions, properties = 'equivalent', 'sqrt_two_prefix,sqrt_neon_total'
elif args.scope == 'new-main':
    functions, properties = 'equivalent', 'sqrt_neon_result,sqrt_two_prefix,sqrt_neon_total,sqrt_join_left,sqrt_count_cast,sqrt_left_frame,sqrt_rvv_values,sqrtvl_bound,sqrtvl_read,sqrtvl_source,sqrtvl_value,sqrt_extend_bound,sqrt_extend_readsrc,sqrt_extend_readout,sqrt_extend_prefix,sqrt_extend_point,sqrt_last_old_point,sqrt_last_old_transport,sqrt_last_value,sqrt_last_prefix,rte'
elif args.scope == 'new-helpers':
    functions = 'proof_sqrt_prefix_extend,proof_sqrtvl_input,proof_sqrt_point'
elif args.scope == 'prefix':
    functions, properties = 'equivalent', 'sqrt_extend_bound,sqrt_extend_readsrc,sqrt_extend_readout,sqrt_extend_prefix,sqrt_extend_point,sqrt_last_old_point,sqrt_last_old_transport,sqrt_last_value,sqrt_last_prefix'
elif args.scope == 'prefix-helper':
    functions = 'proof_sqrt_prefix_extend'
elif args.scope == 'tail':
    functions, properties = 'equivalent', 'sqrt_last_old_point,sqrt_last_old_transport,sqrt_last_value,sqrt_last_prefix'
elif args.scope == 'tail-helper':
    functions = 'proof_sqrt_transport,proof_sqrt_point'
elif args.scope == 'vl-helper':
    functions = 'proof_sqrtvl_input,proof_sqrt_point'
elif args.scope == 'vl-caller':
    functions, properties = 'equivalent', 'sqrtvl_bound,sqrtvl_read,sqrtvl_source,sqrtvl_value,sqrt_rvv_values,sqrt_count_cast,sqrt_left_frame'
elif args.scope == 'frame':
    functions, properties = 'equivalent', 'sqrt_count_cast,sqrt_left_frame'
elif args.scope == 'main':
    functions = 'equivalent'
else:
    functions, properties = 'equivalent', CALLERS
command = ['python3', str(model / 'frama-c.py'), '-wp-why3-config', str(model / 'why3.conf'),
           '-wp-no-why3-detect', '-machdep', 'gcc_x86_64', '-inline-calls', 'test_neon,test_rvv',
           '-inline-stmt-contracts', '-remove-inlined', 'test_neon,test_rvv',
           '-wp', '-wp-rte', '-warn-special-float', 'none', '-wp-model', 'Bytes',
           '-wp-driver', str(source / 'extensions.driver'), '-wp-prover', 'none' if args.scope == 'inventory' else 'tip,z3,cvc5',
           '-wp-timeout', '30', '-wp-memlimit', '1024', '-wp-par', str(args.par),
           '-wp-auto-depth', '12', '-wp-debug', '1', '-wp-msg-key', 'shell,strategy,tactical', '-wp-cache', 'none',
           '-wp-report-json', str(out / 'raw.json'), '-wp-out', str(out / '.build'),
           '-wp-session', str(out / '.session'), '-wp-print']
if functions:
    command += ['-wp-fct', functions]
if properties:
    command += ['-wp-prop', properties]
command += [str(unit)]
launcher = ['bwrap', '--ro-bind', '/', '/', '--bind', '/tmp', '/tmp', '--bind', str(HERE), str(HERE),
            '--dev', '/dev', '--proc', '/proc', '--unshare-net', '--chdir', str(source)] + command
if args.already_in_bwrap:
    launcher = command
runtime_files = {str(p): sha(p) for p in [Path(__file__).resolve(), HERE / 'prepare_harness_candidate.py',
                 HERE / 'candidate-harness-v38/proof.patch', HERE / 'candidate-harness-v38/input-lock.json', model / 'float_model_lock.json']}
(out / 'command.json').write_text(json.dumps({'command': launcher, 'scope': args.scope,
             'source_hashes': before, 'runner_hashes': runtime_files, 'budget_seconds': args.budget,
             'model_before': model_before, 'outer_bwrap_required': args.already_in_bwrap}, indent=2) + '\n')
start = time.monotonic()
with (out / 'stdout.log').open('w') as log:
    try:
        process = subprocess.Popen(launcher, stdout=log, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        process.wait(timeout=args.budget)
        status = {'exit': process.returncode, 'timeout': False}
    except subprocess.TimeoutExpired:
        # The launcher and every descendant prover share this process group.
        try:
            os.killpg(process.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        try:
            process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            pass
        # Even when the parent exits promptly, kill any still-live descendants.
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()
        status = {'exit': process.returncode, 'timeout': True,
                  'process_group_terminated': True}
status.update(elapsed_seconds=round(time.monotonic()-start, 3),
              source_unchanged={p.name: sha(p) for p in source.iterdir() if p.is_file()} == before,
              runners_unchanged=all(sha(Path(p)) == v for p, v in runtime_files.items()),
              scope=args.scope, candidate=lock['candidate'], proof_sha256=lock['proof_sha256'],
              qualification='Local proof scope only; never kernel acceptance.')
model_after = audit_model()
status['model_before'] = model_before
status['model_after'] = model_after
status['all_pinned_model_files_unchanged'] = model_before == model_after and model_after['all_files_match']
if (out / 'raw.json').exists():
    rows = json.loads((out / 'raw.json').read_text())
    ids = [r['goal'] for r in rows]
    status['unique_goal_count'] = len(set(ids))
    status['duplicate_goal_ids'] = sorted(x for x in set(ids) if ids.count(x)>1)
    status['goal_ids_sha256'] = hashlib.sha256(('\n'.join(sorted(ids))+'\n').encode()).hexdigest()
    status['raw_sha256'] = sha(out / 'raw.json')
    status['function_scope'] = functions
    status['proofs_attempted'] = args.scope != 'inventory'
    status.update(total=len(rows), passed=sum(bool(r.get('passed')) for r in rows),
                  pending=[r['goal'] for r in rows if not r.get('passed')])
    if args.scope == 'controls':
        pending = [r for r in rows if not r.get('passed')]
        status['control_gate'] = len(rows)==6 and len(pending)==2 and {
            r['function'] for r in pending} == {'sqrt_context_false','sqrt_context_arbitrary_equal'}
(out / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
print(json.dumps(status, indent=2))
