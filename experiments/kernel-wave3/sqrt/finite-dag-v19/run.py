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
ARITH = 'proof_dag_capacity_step,dag_width31'
SUMMARY = 'proof_dag_box_input,proof_dag_half_width,proof_dag_compare,dag_step_native,dag_two_native,proof_dag_two_congruence,dag_two_pair_equal,bits_float,dag_four_native,proof_dag_four_congruence,dag_four_pair_equal,dag_eight_native,proof_dag_eight_congruence,dag_eight_pair_equal,dag_sixteen_native,proof_dag_sixteen_congruence,dag_sixteen_pair_equal,proof_dag_eight_universal,dag_thirtyone_native,proof_dag31_result,dag_thirtyone_pair_equal'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--name', required=True)
parser.add_argument('--scope', choices=['arith', 'summary', 'all', 'globals', 'controls', 'congruence', 'four', 'eight', 'eight-hi', 'sixteen-lo', 'sixteen-hi', 'sixteen-congruence', 'universal-eight', 'sixteen-congruence-hi', 'thirtyone', 'thirtyone-native', 'widths', 'thirtyone-points', 'shapes', 'result-helper'], required=True)
parser.add_argument('--budget', type=int, default=600)
parser.add_argument('--already-in-bwrap', action='store_true', help='Use the explicit outer bwrap launcher; preserve it in the external execution record.')
parser.add_argument('--par', type=int, default=16)
args = parser.parse_args()
if not all(re.fullmatch(r'[A-Za-z0-9_-]+', x) for x in [args.name]):
    raise ValueError('Unsafe build or run name')
source = HERE / 'source'
lock = json.loads((HERE / 'input-lock.json').read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
before = {p.name: sha(p) for p in source.iterdir() if p.is_file()}
if before != lock['source_sha256'] or sha(HERE / 'prototype.c') != lock['prototype_sha256']:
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
unit = HERE / 'prototype.c'
functions = None
properties = None
if args.scope == 'controls':
    unit = out / 'controls.c'
    unit.write_text('#include "{PROTOTYPE}"\n/*@ assigns \\nothing; ensures \\true; */\nvoid dag_context_true(void) {}\n/*@ assigns \\nothing; ensures \\false; */\nvoid dag_context_false(void) {}\n/*@ assigns \\nothing; ensures a==b; */\nvoid dag_arbitrary_integer(int a,int b) {}\n'.replace('{PROTOTYPE}',str(HERE / 'prototype.c')))
    functions = 'dag_context_true,dag_context_false,dag_arbitrary_integer'
elif args.scope == 'result-helper':
    functions = 'proof_dag31_result'
elif args.scope == 'shapes':
    functions = 'dag_step_native,dag_two_native,dag_four_native,dag_eight_native,dag_sixteen_native,dag_thirtyone_native'
    properties = 'dag_step_width,dag_two_width,dag_four_width,dag_eight_width,dag_sixteen_width,dag_thirtyone_width,dag_step_nan_lo,dag_two_nan_lo,dag_four_nan_lo,dag_eight_nan_lo,dag_sixteen_nan_lo,dag31_nan_lo,dag31_nan_hi'
elif args.scope == 'thirtyone-points':
    functions, properties = 'dag_thirtyone_native', 'dag_thirtyone_lo,dag_thirtyone_hi'
elif args.scope == 'widths':
    functions = 'dag_two_native,dag_four_native,dag_eight_native,dag_sixteen_native,dag_thirtyone_native'
    properties = 'dag_two_width,dag_four_width,dag_eight_width,dag_sixteen_width,dag_thirtyone_width'
elif args.scope == 'thirtyone':
    functions = 'dag_thirtyone_native,proof_dag31_result,dag_thirtyone_pair_equal'
elif args.scope == 'thirtyone-native':
    functions = 'dag_thirtyone_native'
elif args.scope == 'sixteen-congruence-hi':
    functions, properties = 'proof_dag_sixteen_congruence', 'dag_sixteen_same_hi'
elif args.scope == 'universal-eight':
    functions = 'proof_dag_eight_universal'
elif args.scope == 'sixteen-congruence':
    functions = 'proof_dag_eight_universal,proof_dag_sixteen_congruence'
elif args.scope in ['sixteen-lo','sixteen-hi']:
    functions, properties = 'dag_sixteen_native', 'dag_sixteen_' + args.scope.split('-')[1]
elif args.scope == 'eight-hi':
    functions, properties = 'dag_eight_native', 'dag_eight_hi'
elif args.scope == 'eight':
    functions = 'proof_dag_box_input,proof_dag_half_width,proof_dag_compare,dag_step_native,dag_four_native,dag_eight_native,proof_dag_eight_congruence,dag_eight_pair_equal,bits_float'
elif args.scope == 'four':
    functions = 'proof_dag_box_input,proof_dag_half_width,proof_dag_compare,dag_step_native,dag_four_native,proof_dag_four_congruence,dag_four_pair_equal,bits_float'
elif args.scope == 'congruence':
    functions = 'proof_dag_box_input,proof_dag_two_congruence'
elif args.scope == 'globals':
    properties = '@lemma'
elif args.scope == 'arith':
    functions = ARITH
elif args.scope == 'summary':
    functions = SUMMARY
else:
    functions = ARITH + ',' + SUMMARY
command = ['python3', str(model / 'frama-c.py'), '-wp-why3-config', str(model / 'why3.conf'),
           '-wp-no-why3-detect', '-machdep', 'gcc_x86_64', '-inline-calls', 'test_neon,test_rvv',
           '-inline-stmt-contracts', '-remove-inlined', 'test_neon,test_rvv',
           '-wp', '-wp-rte', '-warn-special-float', 'none', '-wp-model', 'Bytes',
           '-wp-driver', str(source / 'extensions.driver'), '-wp-prover', 'tip,z3,cvc5',
           '-wp-timeout', '30', '-wp-memlimit', '1024', '-wp-par', str(args.par),
           '-wp-auto-depth', '32', '-wp-debug', '1', '-wp-msg-key', 'shell,strategy,tactical', '-wp-cache', 'none',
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
runtime_files = {str(p): sha(p) for p in [Path(__file__).resolve(), HERE / 'prototype.c', HERE / 'input-lock.json', model / 'float_model_lock.json']}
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
              scope=args.scope, candidate='finite-dag-v19-real-nan-result-interface', prototype_sha256=lock['prototype_sha256'],
              qualification='Local proof scope only; never kernel acceptance.')
model_after = audit_model()
status['model_before'] = model_before
status['model_after'] = model_after
status['all_pinned_model_files_unchanged'] = model_before == model_after and model_after['all_files_match']
if (out / 'raw.json').exists():
    rows = json.loads((out / 'raw.json').read_text())
    ids = [row['goal'] for row in rows]
    status.update(unique_goal_count=len(set(ids)), duplicate_goal_ids=sorted(g for g in set(ids) if ids.count(g)>1))
    status.update(total=len(rows), passed=sum(bool(r.get('passed')) for r in rows),
                  pending=[r['goal'] for r in rows if not r.get('passed')])
    if args.scope == 'controls':
        pending = [r for r in rows if not r.get('passed')]
        status['control_gate'] = len(rows)==6 and len(pending)==2 and {
            r['function'] for r in pending} == {'dag_context_false','dag_arbitrary_integer'}

# Retained initial WP exports only; not a complete dump of dynamic tactic child queries.
smt_files = sorted((out / '.build').rglob('*.smt2'))
exports = [{'path': str(p.relative_to(out)), 'bytes': p.stat().st_size, 'sha256': sha(p)} for p in smt_files]
metrics = {'scope':args.scope,'prototype_bytes':(HERE/'prototype.c').stat().st_size,
           'retained_smt2_count':len(exports),'retained_smt2_total_bytes':sum(f['bytes'] for f in exports),
           'retained_smt2_largest_bytes':max([f['bytes'] for f in exports],default=0),
           'scope_note':'Retained initial WP exports only; excludes transient tactic child queries and is not peak solver AST or memory.',
           'files':exports}
(out/'query-metrics.json').write_text(json.dumps(metrics,indent=2)+'\n')
status['retained_query_metrics']={k:v for k,v in metrics.items() if k!='files'}

(out / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
print(json.dumps(status, indent=2))
