"""Cold-check original-A integer control facts; no whole-kernel claim."""
import argparse
import concurrent.futures
import json
import resource
import shutil
import subprocess
import time
from pathlib import Path
from paths import PKG, REPO

p = argparse.ArgumentParser()
p.add_argument('--jobs', type=int, required=True)
p.add_argument('--run-dir', required=True)
a = p.parse_args()
assert a.jobs == 32
R = Path(a.run_dir).resolve()
R.mkdir(parents=True, exist_ok=False)
for name in ['ControlModel', 'NeonCountFacts']:
    source = PKG / ('proof/coq/Core' if name == 'ControlModel' else 'proof/coq') / (name + '.v')
    shutil.copy2(source, R / source.name)
flags = json.loads((REPO / '.local/qcp/runtime/coq-flags.json').read_text())['flags']
flags += ['-Q', str(R), 'Qu8Rdsum']
records = []
for name in ['ControlModel', 'NeonCountFacts']:
    cmd = [str(REPO / '.local/qcp/env-exec.sh'), *flags, str(R / (name + '.v'))]
    def compile_one(command):
        def limit():
            resource.setrlimit(resource.RLIMIT_AS, (16*1024**3, 16*1024**3))
        with (R / (name + '.log')).open('w') as log:
            return subprocess.run(command, cwd=R, stdout=log, stderr=subprocess.STDOUT,
                                  timeout=300, preexec_fn=limit).returncode
    start = time.time()
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        try:
            rc = list(pool.map(compile_one, [cmd]))[0]
        except subprocess.TimeoutExpired:
            rc = 124
    records.append(dict(command=cmd, rc=rc, seconds=time.time()-start,
                        address_space_bytes=16*1024**3, timeout_seconds=300))
    (R / 'status.json').write_text(json.dumps(dict(jobs=a.jobs, commands=records,
        whole_kernel_verified=False, scope='original-A integer control facts', rc=rc), indent=2)+'\n')
    print(name, rc, flush=True)
    if rc:
        raise SystemExit(rc)
log = (R / 'NeonCountFacts.log').read_text()
assert log.count('Closed under the global context') == 4
(R / 'assumptions.json').write_text(json.dumps(dict(closed_lemmas=4, unexpected=[]), indent=2)+'\n')
