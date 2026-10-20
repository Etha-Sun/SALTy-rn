"""Bounded Z3 replay of an unchanged exported task; diagnostic, never admission."""
from pathlib import Path
import argparse
from collections import Counter
import hashlib
import json
import os
import resource
import shutil
import signal
import subprocess
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--task', type=Path, required=True)
p.add_argument('--z3', type=Path, required=True)
p.add_argument('--goal', required=True)
p.add_argument('--out', type=Path, required=True)
p.add_argument('--seconds', type=int, default=30)
p.add_argument('--memory', type=int, default=4096)
a = p.parse_args()
if not 1 <= a.seconds <= 120 or not 256 <= a.memory <= 8192:
    raise SystemExit('Diagnostic budgets exceeded')
a.out.mkdir(parents=True, exist_ok=False)
out = a.out.resolve()
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
shutil.copyfile(a.task, out/'task.smt2')
shutil.copyfile(__file__, out/'runner.py')
before = {str(path.resolve()): sha(path) for path in [a.task, a.z3, Path(__file__)]}
command = [str(a.z3.resolve()), '-smt2', '-st', '-T:'+str(a.seconds),
           '-memory:'+str(a.memory), 'trace=true', 'proof=true',
           'trace-file-name='+str(out/'z3.trace'), str(out/'task.smt2')]
(out/'command.json').write_text(json.dumps(command, indent=2)+'\n')
def limits():
    # Trace volume is bounded independently of prover memory/time.
    resource.setrlimit(resource.RLIMIT_FSIZE, (128*1024*1024, 128*1024*1024))
start = time.monotonic()
with (out/'stdout.log').open('w') as stream:
    child = subprocess.Popen(command, stdout=stream, stderr=subprocess.STDOUT,
                             start_new_session=True, preexec_fn=limits)
    try:
        code = child.wait(timeout=a.seconds+10)
        killed = False
    except subprocess.TimeoutExpired:
        os.killpg(child.pid, signal.SIGKILL)
        child.wait()
        code, killed = child.returncode, True
counts = Counter()
trace = out/'z3.trace'
if trace.exists():
    with trace.open(errors='replace') as stream:
        for line in stream:
            if line.startswith('['):
                counts[line.split(']', 1)[0]+']'] += 1
text = (out/'stdout.log').read_text(errors='replace')
verdicts = [line for line in text.splitlines() if line in {'sat','unsat','unknown'}]
result = {'goal_declared_by_caller': a.goal, 'seconds': time.monotonic()-start,
          'exit': code, 'admin_killed': killed, 'stdout_verdicts': verdicts,
          'inputs': before, 'inputs_unchanged': all(sha(path)==digest for path,digest in before.items()),
          'task_sha256': sha(out/'task.smt2'),
          'trace_bytes': trace.stat().st_size if trace.exists() else 0,
          'trace_sha256': sha(trace) if trace.exists() else None,
          'trace_event_counts': counts,
          'peak_child_rss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
          'scope': 'Diagnostic unchanged SMT replay. No C counterexample or kernel proof inferred.',
          'smt_scope_import_tested': False, 'admitted': False}
(out/'result.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(result))
