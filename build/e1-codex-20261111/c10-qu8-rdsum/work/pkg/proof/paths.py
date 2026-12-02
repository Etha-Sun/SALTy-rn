"""External environment discovery; package contents remain relocatable."""
import os
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]

def repository():
    candidates = []
    if os.environ.get('VEKTO_REPO'):
        candidates.append(Path(os.environ['VEKTO_REPO']).resolve())
    candidates.extend(PKG.parents)
    for candidate in candidates:
        if (candidate / '.local/qcp/env-exec.sh').is_file():
            return candidate
    raise RuntimeError('Set VEKTO_REPO to the configured proof environment repository')

REPO = repository()
os.environ['RVV_PTR_LOWER_REPO'] = str(REPO)
LIB = REPO / 'build/e2e3-workers-20261106/intrinsics-v1.6.7'
