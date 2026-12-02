"""run_files.py <run-dir> <timeout> <parallel> <files...> : compile files in parallel, one line per file (inside env-exec.sh)."""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

run = Path(sys.argv[1]).resolve()
tmo = int(sys.argv[2])
par = int(sys.argv[3])
files = [Path(f).resolve() for f in sys.argv[4:]]
config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
flags = config['flags'][2:]
for ns, folder in {'AvxShim': run / 'coq', 'VektoSpec': run / 'coq/Spec', 'VabsBridge': run / 'coq/Bridge', 'VabsUnit': run / 'coq/Unit'}.items():
    flags = flags + ['-Q', str(folder), ns]


def go(f):
    d = f.parent / ('w_' + f.stem)
    d.mkdir(exist_ok=True)
    t = time.monotonic()
    try:
        r = subprocess.run(['coqc', *flags, str(f)], cwd=d, capture_output=True, text=True, timeout=tmo)
        out = [l for l in (r.stdout + r.stderr).split('\n') if l.startswith('Finished') or 'Error' in l or 'rror:' in l]
        res = 'rc=%d' % r.returncode
        tail = ' | '.join(out)[-400:]
    except subprocess.TimeoutExpired:
        res, tail = 'TIMEOUT', ''
    print('%s %s %.0fs %s' % (f.stem, res, time.monotonic() - t, tail), flush=True)


with ThreadPoolExecutor(par) as p:
    list(p.map(go, files))
print('DONE', flush=True)
