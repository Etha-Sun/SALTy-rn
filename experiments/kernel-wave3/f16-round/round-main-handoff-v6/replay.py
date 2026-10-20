#!/usr/bin/env python3
"""Fresh bounded replay of frozen local round dependencies; never an admission tool."""
from pathlib import Path
import argparse
import collections
import concurrent.futures
import hashlib
import importlib.util
import json
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def goals(rows):
    return collections.Counter((x.get('function'), x['property'], x['goal']) for x in rows)


def replay(destination, workers, parallelism, prepare_only):
    frozen = read(HERE / 'case-freeze.json')
    for name, digest in frozen['case_files'].items():
        if sha(HERE / name) != digest:
            raise SystemExit('Frozen case input changed: ' + name)
    model = ROOT / frozen['model_lock']
    if sha(model) != frozen['model_lock_sha256']:
        raise SystemExit('Actual independent model lock changed.')
    watched = {str(Path(n) if Path(n).is_absolute() else ROOT / n): h
               for n, h in read(model)['files'].items()}
    watched[str(model)] = sha(model)
    if any(sha(Path(n)) != h for n, h in watched.items()):
        raise SystemExit('Pinned model/environment changed.')
    target = Path(destination).resolve()
    if not target.is_relative_to(Path('/tmp')):
        raise SystemExit('Replay destination must be a new directory under /tmp/.')
    module_spec = importlib.util.spec_from_file_location('round_frozen_prepare', HERE / 'prepare.py')
    module = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(module)
    module.prepare(target)
    for name, digest in frozen['snapshot'].items():
        if sha(target / 'annotated' / name) != digest:
            raise SystemExit('Fresh reconstruction differs from checked snapshot: ' + name)
    watched.update({str(p): sha(p) for p in (target / 'annotated').iterdir() if p.is_file()})
    (target / 'inputs-before.json').write_text(json.dumps(watched, indent=2) + '\n')
    commands = {}
    for name, template in read(HERE / 'replay-commands.json').items():
        command = [part.replace('{ROOT}', str(ROOT)).replace('{RUN}', str(target))
                   for part in template]
        command[command.index('-wp-par') + 1] = str(parallelism)
        commands[name] = command
    (target / 'commands.json').write_text(json.dumps(commands, indent=2) + '\n')
    if prepare_only:
        print(json.dumps({'phase': 'prepared-only', 'checks_run': False, 'destination': str(target)}))
        return

    def run(item):
        name, command = item
        launch = ['bwrap', '--ro-bind', '/', '/', '--bind', '/tmp', '/tmp',
                  '--dev', '/dev', '--proc', '/proc', '--unshare-net',
                  '--chdir', str(target / 'annotated'), *command]
        started = time.monotonic()
        with (target / (name + '.log')).open('w') as log:
            try:
                result = subprocess.run(launch, stdout=log, stderr=subprocess.STDOUT, timeout=180)
                record = {'exit': result.returncode}
            except subprocess.TimeoutExpired:
                record = {'timeout': True}
        record['seconds'] = time.monotonic() - started
        raw_path = target / (name + '-raw.json')
        rows = read(raw_path) if raw_path.exists() else []
        expected = read(HERE / 'expected-goals.json')[name]
        record.update(total=len(rows), passed=sum(bool(x['passed']) for x in rows),
                      goal_multiset_equal=goals(rows) == goals(expected),
                      pending=[x['goal'] for x in rows if not x['passed']],
                      raw_sha256=sha(raw_path) if raw_path.exists() else None)
        if name == 'control':
            positives = [x for x in rows if x.get('function') == 'round_control_true']
            negatives = [x for x in rows if x['property'].endswith('_ensures') and
                         x.get('function') in {'round_control_false', 'round_control_arbitrary_value'}]
            record['scope_pass'] = (record.get('exit') == 0 and record['goal_multiset_equal'] and
                                    bool(positives) and all(x['passed'] for x in positives) and
                                    len(negatives) == 2 and not any(x['passed'] for x in negatives))
        else:
            record['scope_pass'] = (record.get('exit') == 0 and bool(rows) and
                                    record['goal_multiset_equal'] and all(x['passed'] for x in rows))
        return name, record

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as executor:
        results = dict(executor.map(run, commands.items()))
    unchanged = all(sha(Path(n)) == h for n, h in watched.items())
    report = {'scope': 'Local caller/body/global/control dependency replay only; not full kernel or admission.',
              'results': results, 'inputs_unchanged': unchanged,
              'local_dependency_replay_passed': unchanged and all(x['scope_pass'] for x in results.values()),
              'kernel_complete': False, 'original_v6_net_closures_claimed': 0}
    (target / 'review.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))
    if not report['local_dependency_replay_passed']:
        raise SystemExit(1)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination')
    parser.add_argument('--workers', type=int, choices=range(1, 6), default=4)
    parser.add_argument('--wp-par', type=int, choices=[24, 32, 64, 128], default=64)
    parser.add_argument('--prepare-only', action='store_true')
    args = parser.parse_args()
    replay(args.destination, args.workers, args.wp_par, args.prepare_only)
