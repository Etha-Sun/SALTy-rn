"""dbgcoq.py <run-dir> <file.v> <timeout> : compile one file with the run's Coq paths (inside env-exec.sh)."""
import json, os, subprocess, sys, time
from pathlib import Path

run = Path(sys.argv[1]).resolve()
f = Path(sys.argv[2]).resolve()
config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
flags = config['flags'][2:]
for ns, folder in {'AvxShim': run / 'coq', 'VektoSpec': run / 'coq/Spec', 'VabsBridge': run / 'coq/Bridge', 'VabsUnit': run / 'coq/Unit'}.items():
    flags = flags + ['-Q', str(folder), ns]
d = f.parent / ('w_' + f.stem)
d.mkdir(exist_ok=True)
t = time.monotonic()
try:
    r = subprocess.run(['coqc', *flags, str(f)], cwd=d, capture_output=True, text=True, timeout=int(sys.argv[3]))
    print(r.stdout[-6000:], r.stderr[-1500:], 'rc=%d' % r.returncode)
except subprocess.TimeoutExpired as e:
    print((e.stdout or b'')[-3000:], 'TIMEOUT')
print('%.0fs' % (time.monotonic() - t))
