"""Independent bounded replay of the partial v23 snapshot, with real model hashes."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SQRT = ROOT / 'experiments/kernel-wave3/sqrt'
MODEL = SQRT / 'model-native32-direct'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def save(name, data):
    (HERE / name).write_text(json.dumps(data, indent=2) + '\n')


model_files = json.loads((MODEL / 'float_model_lock.json').read_text())['files']
bad = [p for p, digest in model_files.items() if sha(Path(p)) != digest]
if bad:
    raise RuntimeError('Model drift before replay: ' + str(bad[:3]))
runtime = {str(p): sha(p) for p in [Path(__file__).resolve(), SQRT / 'run_candidate.py',
           SQRT / 'prepare_candidate.py', SQRT / 'candidate/input-lock.json',
           SQRT / 'candidate/proof.patch', MODEL / 'float_model_lock.json']}
save('before.json', {'runtime': runtime, 'model_files': len(model_files),
                    'model_mismatches': bad, 'scope': 'Partial local proof, no kernel admission.'})
build = 'root-independent-v23'
subprocess.run([sys.executable, str(SQRT / 'prepare_candidate.py'), '--name', build],
               check=True, timeout=60, stdout=subprocess.DEVNULL)


def run(scope):
    command = [sys.executable, str(SQRT / 'run_candidate.py'), '--build', build,
               '--name', 'root-' + scope + '-v23', '--scope', scope,
               '--budget', '600', '--par', '16' if scope == 'stores' else '8']
    start = time.monotonic()
    with (HERE / (scope + '-console.log')).open('w') as log:
        result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, timeout=660)
    status = SQRT / 'diagnostics' / ('root-' + scope + '-v23') / 'status.json'
    return scope, {'supervisor_exit': result.returncode,
                   'seconds': round(time.monotonic() - start, 3),
                   'status': json.loads(status.read_text()) if status.exists() else None}


with ThreadPoolExecutor(max_workers=3) as pool:
    results = dict(pool.map(run, ['stores', 'globals', 'controls']))
results['posthash'] = {
    'runtime_unchanged': all(sha(Path(p)) == digest for p, digest in runtime.items()),
    'model_files': len(model_files),
    'model_mismatches': [p for p, digest in model_files.items() if sha(Path(p)) != digest],
}
results['scope'] = 'Independent partial replay; no whole-kernel result or admission.'
save('results.json', results)
print(json.dumps(results, indent=2))
