"""Check fresh strict patch replay against intended C/H, then canonical restoration."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('candidate', type=Path)
p.add_argument('--previous', type=Path)
a = p.parse_args()
root = Path(__file__).resolve().parents[3]
b = a.candidate.resolve()
spec = importlib.util.spec_from_file_location('core', root/'tools/shim_c_check.py')
core = importlib.util.module_from_spec(spec)
spec.loader.exec_module(core)
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
rows = []
with tempfile.TemporaryDirectory(prefix='transpose-package-replay-') as tmp:
    dest = Path(tmp)
    shutil.copytree(b/'draft/plain', dest, dirs_exist_ok=True)
    patch = subprocess.run(['patch', '--batch', '--fuzz=0', '-p1', '-i', str(b/'case/proof.patch')], cwd=dest, capture_output=True, text=True)
    if patch.returncode:
        raise RuntimeError(patch.stdout + patch.stderr)
    for before in sorted((b/'draft/plain').iterdir()):
        if before.suffix not in {'.c', '.h'}:
            continue
        intended = b/'draft/annotated'/before.name
        actual = b/'case/.build/prepare01/annotated'/before.name
        assert (dest/before.name).read_bytes() == intended.read_bytes(), before.name
        expected = core.restore_assert_locations(before.read_text(), intended.read_text(), './'+before.name)
        assert actual.read_bytes() == expected.encode(), before.name
        item = dict(file=before.name, strict_replay_equals_intended=True, canonical_restore_equals_actual=True, canonical_sha256=sha(actual))
        if a.previous:
            prev = a.previous.resolve()/'case/.build/prepare01/annotated'/before.name
            item['equals_previous'] = actual.read_bytes() == prev.read_bytes()
        rows.append(item)
report = dict(passed=True, scope='Packaging/source identity only, not proof', proof_sha256=sha(b/'case/proof.patch'), checker_sha256=sha(root/'tools/shim_c_check.py'), auditor_sha256=sha(Path(__file__)), files=rows, patch_output=patch.stdout)
out = b/'packaging-audit.json'
with out.open('x') as f:
    f.write(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))
