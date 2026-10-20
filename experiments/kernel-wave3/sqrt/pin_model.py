"""Pin this independently rebuilt model once, before any proof attempt."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODEL = HERE / 'model-native32-direct'
OLD = ROOT.parent / 'shim-c/experiments/shim-c-v2'
lock = MODEL / 'float_model_lock.json'
if lock.exists():
    raise SystemExit('Never refresh a live lock; make a new independent version')
files = [HERE / 'restore_native32.py', HERE / 'pin_model.py']
files += [p for p in MODEL.iterdir() if p.is_file() and p.suffix in {'.py', '.drv', '.conf', '.driver', '.json'}]
for directory in [MODEL / 'wp-share', MODEL / '.build/install',
                  OLD / 'model-plus/libc',
                  OLD / 'environment-recovery-local/.build/opam/shim-local/share/why3']:
    files += [p for p in directory.rglob('*') if p.is_file()]
files += [OLD / 'environment-recovery-local/.build/opam/shim-local/bin/why3']
files += [OLD / 'handoff-solvers/.build/bin' / name for name in ['z3', 'cvc5']]
data = {
    'version': 'independent-wave3-native32-direct-v01',
    'qualification': 'Awaiting independent semantic controls; diagnostic use only.',
    'loadpaths': [],
    'share': str((MODEL / 'wp-share').relative_to(ROOT)),
    'why3_config': str((MODEL / 'why3.conf').relative_to(ROOT)),
    'files': {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
    'scope': 'Rebuilt exact v6 frontend; direct native codec share differs explicitly. No old result inherited.',
}
lock.write_text(json.dumps(data, indent=2) + '\n')
print('locked inputs', len(data['files']), 'lock sha256', hashlib.sha256(lock.read_bytes()).hexdigest())
