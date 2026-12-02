"""Exact MSG02v size_t repair plus user-signed MSG02z QCP007 alpha patch."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

PATCH_SHA256='1990b82dd53a8d57181ca74ac6ec0a1a6fc4b12916f7867607b544595a3ab4f8'
def check_a(root):
    root=Path(root)
    original=(root/'impl/f32-maxpool.A-neon.c').read_text()
    old='for (int k = (int) kernel_elements - 9; k > 0; k -= 9)'
    new='for (size_t k = kernel_elements > 9 ? kernel_elements - 9 : 0; k > 0; k = k > 9 ? k - 9 : 0)'
    assert original.count(old)==1
    base=original.replace(old,new,1)
    import difflib
    expected=''.join(difflib.unified_diff(original.splitlines(True),base.splitlines(True),
        fromfile='a/impl/f32-maxpool.A-neon.c',tofile='b/variants/f32-maxpool.A_fixed-neon.c'))
    assert (root/'variants/A_fixed-size_t.patch').read_text()==expected
    patch=root/'variants/A_fixed-qcp007-alpha.approved.patch'
    assert hashlib.sha256(patch.read_bytes()).hexdigest()==PATCH_SHA256
    # Reapply the approved artifact strictly, including in each fresh gate run.
    ledger_root=root if(root/'ledger.json').exists()else root/'pkg'
    pin=json.loads((ledger_root/'ledger.json').read_text())['pinned_tools']['patch']
    assert hashlib.sha256(Path(pin['path']).read_bytes()).hexdigest()==pin['sha256']
    with tempfile.TemporaryDirectory(prefix='c05-approved-alpha-') as td:
        d=Path(td);q=d/'pkg/variants/f32-maxpool.A_fixed-neon.c';q.parent.mkdir(parents=True)
        q.write_text(base)
        r=subprocess.run([pin['path'],'--fuzz=0','--batch','-p1','-i',str(patch.resolve())],cwd=d,
                         capture_output=True,text=True,timeout=30)
        assert r.returncode==0,r.stdout+r.stderr
        assert 'fuzz' not in r.stdout.lower() and 'offset' not in r.stdout.lower()
        assert q.read_bytes()==(root/'variants/f32-maxpool.A_fixed-neon.c').read_bytes()
    return True
