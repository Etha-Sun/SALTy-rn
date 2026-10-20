#!/usr/bin/env python3
"""Restore only this independent, ignored WP share from pinned parent inputs."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess

here = Path(__file__).resolve().parent
lock = json.loads((here / 'model-lock.json').read_text())
parent = Path(lock['base']) / 'wp-share'
target = here / '.build/wp-share'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

# Check the original share before applying the one explicit native-abs delta.
for source in parent.rglob('*'):
    if source.is_file() and sha(source) != lock['files'].get(str(source)):
        raise SystemExit('Unpinned or changed parent share: ' + str(source))
if target.exists():
    raise SystemExit('Share already exists; preserve it and use its model-lock check.')
shutil.copytree(parent, target)
subprocess.run(['patch', '--batch', '--fuzz=0', '-p1', '-i',
                str(here / 'native-abs.patch')], cwd=target.parent, check=True)
for name, digest in lock['files'].items():
    path = Path(name)
    if path.is_relative_to(target) and sha(path) != digest:
        raise SystemExit('Restored share hash mismatch: ' + name)
print('Restored independent WP share; all pinned share hashes match.')
