import os
from pathlib import Path
def repo_root(start):
 explicit=os.environ.get('VEKTO_REPO') or os.environ.get('RVV_PTR_LOWER_REPO')
 candidates=[Path(explicit)] if explicit else [Path(start).resolve(),*Path(start).resolve().parents]
 for p in candidates:
  if (p/'.local/qcp/env-exec.sh').is_file():return p.resolve()
 raise RuntimeError('Set VEKTO_REPO to the provisioned repository')
