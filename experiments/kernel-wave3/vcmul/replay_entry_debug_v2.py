"""Replay the frozen entry01 scope with explicit resource limits and raw diagnostics."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--name', required=True)
p.add_argument('--memory', type=int, default=4096)
p.add_argument('--parallel', type=int, default=8)
p.add_argument('--seconds', type=int, default=60)
a = p.parse_args()
root = Path(__file__).resolve().parent
out = root / a.name
out.mkdir(exist_ok=False)
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
lock = root / 'model-lock.json'
pins = json.loads(lock.read_text())['files']
if any(sha(path) != digest for path, digest in pins.items()):
    raise SystemExit('model pin mismatch before execution')
command = json.loads((root / 'entry02-debug/command.json').read_text())
replacements = {'-wp-par': str(a.parallel), '-wp-timeout': str(a.seconds),
                '-wp-memlimit': str(a.memory), '-wp-report-json': str(out/'raw.json'),
                '-wp-out': str(root/'.build'/a.name),
                '-wp-session': str(root/'.build'/(a.name+'-session'))}
for flag, value in replacements.items():
    command[command.index(flag)+1] = value
source = Path(command[command.index('-wp-timeout')-1]).parent
inputs = {str(path): sha(path) for path in source.iterdir() if path.is_file()}
(out/'command.json').write_text(json.dumps(command, indent=2)+'\n')
(out/'input-hashes.json').write_text(json.dumps(inputs, indent=2)+'\n')
start = time.monotonic()
with (out/'stdout.log').open('w') as stream:
    try:
        result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, timeout=360, cwd=source)
        code = result.returncode
    except subprocess.TimeoutExpired:
        code = 124
raw = json.loads((out/'raw.json').read_text()) if (out/'raw.json').exists() else []
status = {'exit': code, 'seconds': time.monotonic()-start,
          'passed': sum(bool(row.get('passed')) for row in raw), 'total': len(raw),
          'pending': [row for row in raw if not row.get('passed')],
          'model_files': len(pins), 'model_lock_sha256': sha(lock),
          'model_files_unchanged': all(sha(path)==digest for path,digest in pins.items()),
          'source_files_unchanged': all(sha(path)==digest for path,digest in inputs.items()),
          'cwd': str(source), 'runner_sha256': sha(__file__), 'complete': False, 'admitted': False}
(out/'status.json').write_text(json.dumps(status, indent=2)+'\n')
print(json.dumps(status))
