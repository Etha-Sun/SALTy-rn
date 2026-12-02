"""Assemble the workspace layout the pinned intrinsic library's own difftest drivers expect (the same layout as the library's gate/mkws.sh,
restricted to x86 + common + rvv): <ws>/x86ws/{lib/{x86,common},tools,inventory.json} and <ws>/rvvws/{lib/rvv,tools,inventory.json}.
Everything is copied from the pinned library directory (whose SHA256SUMS hash is in ledger.json)."""
import shutil
from pathlib import Path

SKIP = shutil.ignore_patterns('__pycache__', '*.vo', '*.glob', '*.vos', '*.vok', 'baseline-v166', 'crosscheck')


def assemble(lib, ws):
    lib, ws = Path(lib), Path(ws)
    shutil.copytree(lib / 'x86', ws / 'x86ws/lib/x86', ignore=SKIP)
    shutil.copytree(lib / 'common', ws / 'x86ws/lib/common', ignore=SKIP)
    shutil.copytree(lib / 'gate/x86-tools', ws / 'x86ws/tools', ignore=SKIP)
    shutil.copy(lib / 'gate/x86-inventory.json', ws / 'x86ws/inventory.json')
    shutil.copytree(lib / 'rvv', ws / 'rvvws/lib/rvv', ignore=SKIP)
    shutil.copytree(lib / 'gate/rvv-tools', ws / 'rvvws/tools', ignore=SKIP)
    shutil.copy(lib / 'gate/rvv-inventory.json', ws / 'rvvws/inventory.json')
