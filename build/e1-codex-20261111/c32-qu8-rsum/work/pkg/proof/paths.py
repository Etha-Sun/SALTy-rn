import os
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
def find_repo():
    if os.environ.get('VEKTO_REPO'): return Path(os.environ['VEKTO_REPO']).resolve()
    for p in PKG.parents:
        if (p/'.local/qcp/env-exec.sh').exists(): return p
    raise RuntimeError('Set VEKTO_REPO to the configured proof environment')
REPO=find_repo()
LIB=Path(os.environ.get('VEKTO_INTRINSICS',str(REPO/'build/e2e3-workers-20261106/intrinsics-v1.7.4')))
TOOLS=Path(os.environ.get('VEKTO_ISA_TOOLS',str(REPO/'research/sol-pipeline-comparison-20261030/tools')))
