"""Resolve pinned external dependencies without binding the package to its old location."""
import os
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
def repository_root():
    configured=os.environ.get('VEKTO_REPO_ROOT')
    candidates=[Path(configured).expanduser().resolve()] if configured else list(PKG.parents)
    for root in candidates:
        if (root/'.local/qcp/runtime/coq-flags.json').is_file():return root
    raise RuntimeError('Set VEKTO_REPO_ROOT to the configured Vekto repository; package files are resolved locally.')
ROOT=repository_root()
def external(name):
    p=Path(name)
    return p if p.is_absolute() else ROOT/p
