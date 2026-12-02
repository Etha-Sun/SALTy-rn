import os
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
def repo_root():
 candidates=[]
 if os.environ.get('VEKTO_REPO'):candidates.append(Path(os.environ['VEKTO_REPO']))
 for start in [PKG,Path.cwd()]:candidates.extend([start,*start.parents])
 for p in candidates:
  if (p/'.local/qcp/env-exec.sh').is_file() and (p/'research/sol-pipeline-comparison-20261030/tools/ziglang/zig').is_file():return p.resolve()
 raise RuntimeError('Set VEKTO_REPO to the configured repository root.')
ROOT=repo_root();LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.7.3';ENV=ROOT/'.local/qcp/env-exec.sh'
