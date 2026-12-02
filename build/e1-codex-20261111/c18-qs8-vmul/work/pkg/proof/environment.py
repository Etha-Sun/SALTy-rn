"""Locate the configured external toolchain independently of the package location."""
import pathlib,json

def repo_root(package):
 package=pathlib.Path(package).resolve()
 for root in package.parents:
  if (root/'.local/qcp/env-exec.sh').is_file():return root
 # External library/toolchain locations are intentionally pinned in the ledger.
 root=pathlib.Path(json.loads((package/'ledger.json').read_text())['unified_library']).parents[2]
 assert (root/'.local/qcp/env-exec.sh').is_file(),root
 return root
