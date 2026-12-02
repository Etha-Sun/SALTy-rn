"""Locate the pinned external environment independently of package placement."""
import pathlib,json,os
P=pathlib.Path(__file__).resolve().parents[1]
def repository_root():
 ledger=json.loads((P/'ledger.json').read_text())
 candidates=[pathlib.Path(s) for s in ledger['proof_environment'] if s.endswith('/.local/qcp/env-exec.sh')]
 assert len(candidates)==1
 return candidates[0].parents[2]
ROOT=repository_root()

# The pinned rule tool supports this explicit external-toolchain root.
os.environ["RVV_PTR_LOWER_REPO"]=str(ROOT)
