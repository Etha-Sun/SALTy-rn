"""Bounded diagnostics only; raw JSON is never a complete-kernel certificate."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import signal
import subprocess
import time

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('name')
parser.add_argument('--functions', required=True)
parser.add_argument('--properties')
parser.add_argument('--source', type=Path, default=HERE / '.build/prep/annotated/unit.c')
parser.add_argument('--timeout', type=int, default=30)
parser.add_argument('--budget', type=int, default=300)
parser.add_argument('--par', type=int, default=24)
parser.add_argument('--provers', default='tip,z3,cvc5')
parser.add_argument('--print-goals', action='store_true')
args = parser.parse_args()
out = HERE / 'diagnostics' / args.name
out.mkdir(parents=True, exist_ok=False)
model = HERE / 'model-native32-direct'
command = ['python3', str(model / 'frama-c.py'), '-wp-why3-config', str(model / 'why3.conf'),
           '-wp-no-why3-detect', '-machdep', 'gcc_x86_64',
           '-inline-calls', 'test_neon,test_rvv', '-inline-stmt-contracts',
           '-remove-inlined', 'test_neon,test_rvv', '-wp', '-wp-rte', '-warn-special-float', 'none',
           '-wp-model', 'Bytes', '-wp-driver', str(HERE / '.build/prep/original/extensions.driver'),
           '-wp-fct', args.functions, '-wp-prover', args.provers, '-wp-timeout', str(args.timeout),
           '-wp-debug', '1', '-wp-msg-key', 'shell,strategy,tactical',
           '-wp-memlimit', '1024', '-wp-par', str(args.par), '-wp-auto-depth', '4',
           '-wp-report-json', str(out / 'raw.json'), '-wp-out', str(HERE / '.build' / args.name),
           '-wp-session', str(HERE / '.build' / (args.name + '-session')),
           '-wp-cache', 'none', str(args.source.resolve())]
if args.properties:
    command += ['-wp-prop', args.properties]
if args.print_goals:
    command += ['-wp-print']
source = args.source.resolve()
input_hashes = {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in source.parent.iterdir() if p.is_file() and p.suffix in {'.c', '.h', '.driver'}}
input_hashes[str(Path(__file__).resolve())] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
input_hashes[str(model / 'float_model_lock.json')] = hashlib.sha256((model / 'float_model_lock.json').read_bytes()).hexdigest()
(out / 'command.json').write_text(json.dumps({'command': command, 'cwd': str(source.parent),
                                            'budget_seconds': args.budget, 'source_hashes': input_hashes}, indent=2) + '\n')
start = time.monotonic()
with (out / 'stdout.log').open('w') as log:
    try:
        process = subprocess.Popen(command, cwd=source.parent, stdout=log, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        process.wait(timeout=args.budget)
        status = {'exit': process.returncode, 'timeout': False}
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()
        status = {'exit': process.returncode, 'timeout': True, 'process_group_terminated': True}
status['elapsed_seconds'] = round(time.monotonic() - start, 3)
status['scope'] = 'Selected-function diagnostic; no kernel acceptance.'
status['source_unchanged'] = all(Path(p).is_file() and hashlib.sha256(Path(p).read_bytes()).hexdigest() == digest
                                 for p, digest in input_hashes.items())
if (out / 'raw.json').exists():
    rows = json.loads((out / 'raw.json').read_text())
    status.update(total=len(rows), passed=sum(bool(r.get('passed')) for r in rows),
                  pending=[{'goal': r.get('goal'), 'property': r.get('property'), 'function': r.get('function')}
                           for r in rows if not r.get('passed')])
(out / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
print(json.dumps(status, indent=2))
