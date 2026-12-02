"""split_chunks.py <run-dir> <timeout-s> <parallel> <chunk numbers...>
Splits generated kproof chunks into one-lemma files and compiles each with timeout; prints a result line per lemma.
Must run inside env-exec.sh (needs QCP_COQ_FLAGS)."""
import json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

run = Path(sys.argv[1]).resolve()
tmo = int(sys.argv[2])
par = int(sys.argv[3])
chunks = sys.argv[4:]
config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
flags = config['flags'][2:]
for ns, folder in {'AvxShim': run / 'coq', 'VektoSpec': run / 'coq/Spec', 'VabsBridge': run / 'coq/Bridge', 'VabsUnit': run / 'coq/Unit'}.items():
    flags = flags + ['-Q', str(folder), ns]
out = run / 'split'
out.mkdir(exist_ok=True)
jobs = []
for c in chunks:
    text = (run / 'coq/Unit' / ('kproof_c%s.v' % c)).read_text()
    head, _, rest = text.partition('Lemma ')
    for i, body in enumerate(re.split(r'(?=^Lemma )', 'Lemma ' + rest, flags=re.M)):
        if not body.strip():
            continue
        name = re.match(r'Lemma (\S+)', body).group(1)
        f = out / ('c%s_%d.v' % (c, i))
        f.write_text(head + body)
        jobs.append((c, i, name, f))


def go(job):
    c, i, name, f = job
    t = time.monotonic()
    d = out / ('w_c%s_%d' % (c, i))
    d.mkdir(exist_ok=True)
    try:
        r = subprocess.run(['coqc', *flags, str(f)], cwd=d, capture_output=True, text=True, timeout=tmo)
        res = 'rc=%d' % r.returncode
        tail = (r.stdout + r.stderr)[-300:].replace('\n', ' ')
    except subprocess.TimeoutExpired:
        res, tail = 'TIMEOUT', ''
    print('c%s_%d %s %s %.0fs %s' % (c, i, name, res, time.monotonic() - t, tail), flush=True)


with ThreadPoolExecutor(par) as p:
    list(p.map(go, jobs))
print('DONE', flush=True)
