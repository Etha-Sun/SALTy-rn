from pathlib import Path
import os
PKG=Path(__file__).resolve().parents[1]
ROOT=Path(os.environ['VEKTO_ROOT']).resolve() if 'VEKTO_ROOT' in os.environ else next(p for p in PKG.parents if (p/'.local/qcp/env-exec.sh').exists())
LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.7.3'
ENV=ROOT/'.local/qcp/env-exec.sh'
