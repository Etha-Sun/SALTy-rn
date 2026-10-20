"""Rebuild the frozen round-v6 source into a fresh independent audit directory."""
from pathlib import Path
import argparse, contextlib, hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--build', required=True)
args = parser.parse_args()
if not re.fullmatch(r'[A-Za-z0-9_-]+', args.build):
    raise ValueError('Unsafe build name')
lock = json.loads((HERE / 'input-lock.json').read_text())
case = ROOT / lock['case']
if sha(case / 'case-freeze.json') != lock['case_freeze_sha256']:
    raise RuntimeError('Frozen case changed')
frozen = json.loads((case / 'case-freeze.json').read_text())
if any(sha(case / name) != digest for name, digest in frozen['case_files'].items()):
    raise RuntimeError('Frozen case inputs changed')
model = ROOT / lock['model_lock']
if sha(model) != lock['model_lock_sha256']:
    raise RuntimeError('Actual model lock changed')
if any(sha(Path(name)) != digest for name, digest in json.loads(model.read_text())['files'].items()):
    raise RuntimeError('Actual pinned model file changed')
target = HERE / '.build' / args.build
if target.exists():
    raise RuntimeError('Fresh build name required')
module_spec = importlib.util.spec_from_file_location('round_frozen_prepare', case / 'prepare.py')
module = importlib.util.module_from_spec(module_spec)
module_spec.loader.exec_module(module)
with contextlib.redirect_stdout(sys.stderr):
    module.prepare(target)
actual = {p.name: sha(p) for p in (target / 'annotated').iterdir() if p.is_file()}
if actual != lock['annotated_sha256']:
    raise RuntimeError('Reconstruction differs from pinned snapshot')
guard = json.loads((target / 'source-guard.json').read_text())
if guard['tokens'] != 5609 or not guard['public_spec_bytes_equal']:
    raise RuntimeError('Original public source guard differs')
print(json.dumps({'build': args.build, 'source': str(target / 'annotated'),
                  'tokens': 5609, 'public_spec_bytes_equal': True,
                  'proof_sha256': lock['proof_sha256'],
                  'checks_run': 'Source/model reconstruction only, no solver.'}, indent=2))
