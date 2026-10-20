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
ROOT = HERE.parents[3]
SCOPE = json.loads((HERE / 'scope.json').read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--build', required=True)
parser.add_argument('--name', required=True)
parser.add_argument('--scope', choices=['closure', 'reachable', 'main', 'helpers', 'stores', 'globals', 'controls'], required=True)
parser.add_argument('--budget', type=int, default=600)
parser.add_argument('--already-in-bwrap', action='store_true', help='Use the explicit outer bwrap launcher; preserve it in the external execution record.')
parser.add_argument('--par', type=int, default=64)
parser.add_argument('--print-goals', action='store_true')
parser.add_argument('--prepare-only', action='store_true')
args = parser.parse_args()
if not all(re.fullmatch(r'[A-Za-z0-9_-]+', x) for x in [args.build, args.name]):
    raise ValueError('Unsafe build or run name')
source = HERE / '.build' / args.build / 'annotated'
lock = json.loads((HERE / 'input-lock.json').read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
before = {p.name: sha(p) for p in source.iterdir() if p.is_file()}
if before != lock['annotated_sha256']:
    raise RuntimeError('Source differs from pinned candidate')
model = ROOT / 'experiments/kernel-wave3/sqrt/model-native32-direct'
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
    unit = source / 'control.c'
    functions = 'round_control_true,round_control_false,round_control_arbitrary_value'
elif args.scope == 'globals':
    properties = '@lemma'
elif args.scope == 'closure':
    functions = ','.join(SCOPE['canonical_body_functions'])
elif args.scope == 'reachable':
    functions = ','.join(SCOPE['functions'])
elif args.scope == 'main':
    functions = 'equivalent'
elif args.scope == 'helpers':
    functions = ','.join(x for x in SCOPE['canonical_body_functions'] if x.startswith('proof_'))
elif args.scope == 'stores':
    functions = 'vst1q_f32,vst1_f32,vst1_lane_f32,__riscv_vse32_v_f32m8'
command = ['python3', str(model / 'frama-c.py'), '-wp-why3-config', str(model / 'why3.conf'),
           '-wp-no-why3-detect', '-machdep', 'gcc_x86_64', '-inline-calls', 'test_neon,test_rvv',
           '-inline-stmt-contracts', '-remove-inlined', 'test_neon,test_rvv',
           '-wp', '-wp-rte', '-warn-special-float', 'none', '-wp-model', 'Bytes',
           '-wp-driver', str(source / 'extensions.driver'), '-wp-prover', 'tip,z3,cvc5',
           '-wp-timeout', '30', '-wp-memlimit', '1024', '-wp-par', str(args.par),
           '-wp-auto-depth', '12', '-wp-msg-key', 'shell', '-wp-cache', 'none',
           '-wp-report-json', str(out / 'raw.json'), '-wp-out', str(out / '.build'),
           '-wp-session', str(out / '.session')]
if args.print_goals:
    command += ['-wp-print']
if functions:
    command += ['-wp-fct', functions]
if properties:
    command += ['-wp-prop', properties]
command += [str(unit)]
launcher = ['bwrap', '--ro-bind', '/', '/', '--bind', '/tmp', '/tmp', '--bind', str(HERE), str(HERE),
            '--dev', '/dev', '--proc', '/proc', '--unshare-net', '--chdir', str(source)] + command
if args.already_in_bwrap:
    launcher = command
runtime_files = {str(p): sha(p) for p in [Path(__file__).resolve(), HERE / 'prepare.py', HERE / 'scope.json',
                 ROOT / lock['case'] / 'proof.patch', HERE / 'input-lock.json', model / 'float_model_lock.json']}
case = ROOT / lock['case']
if sha(case / 'case-freeze.json') != lock['case_freeze_sha256']:
    raise RuntimeError('Frozen case changed')
frozen_case = json.loads((case / 'case-freeze.json').read_text())
case_inputs = {str(case / name): digest for name, digest in frozen_case['case_files'].items()}
if any(sha(Path(p)) != digest for p,digest in case_inputs.items()):
    raise RuntimeError('Frozen case inputs changed')
runtime_files.update(case_inputs)
runtime_files[str(case / 'case-freeze.json')] = lock['case_freeze_sha256']
(out / 'command.json').write_text(json.dumps({'command': launcher, 'scope': args.scope,
             'source_hashes': before, 'runner_hashes': runtime_files, 'budget_seconds': args.budget,
             'model_before': model_before, 'outer_bwrap_required': args.already_in_bwrap}, indent=2) + '\n')
if args.prepare_only:
    prepared = {'checks_run': False, 'phase': 'prepared-only', 'scope': args.scope, 'function_scope': functions, 'model_before': model_before, 'proof_sha256': lock['proof_sha256']}
    (out / 'status.json').write_text(json.dumps(prepared,indent=2)+'\n')
    print(json.dumps(prepared,indent=2))
    raise SystemExit(0)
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
              scope=args.scope, candidate='round-main-handoff-v6-readonly-closure', proof_sha256=lock['proof_sha256'],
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
    status.update(total=len(rows), passed=sum(bool(r.get('passed')) for r in rows),
                  pending=[r['goal'] for r in rows if not r.get('passed')])
    if args.scope == 'controls':
        pending = [r for r in rows if not r.get('passed')]
        status['control_gate'] = len(rows)==6 and len(pending)==2 and {
            r['function'] for r in pending} == {'round_control_false','round_control_arbitrary_value'}
(out / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
print(json.dumps(status, indent=2))
