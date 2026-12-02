"""Shared helpers of proof/check.py (x64 package): paths, sha256, subprocess runner with log, gate records."""
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

PKG = Path(__file__).resolve().parents[2]            # the package root (work/)
REPO = Path('/srv/home/yuechunsun/tools/lean')
XNNPACK = REPO / 'benchmark/XNNPACK'
REPO_TOOL = REPO / 'tools/rvv_ptr_lower'                 # the repository's current tool (informative only)
TOOL = PKG / 'proof/tool'                                  # the rule tool pinned INSIDE the package (copy of the repository version named in ledger.json)
QCPENV = REPO / '.local/qcp/env-exec.sh'
# the pinned intrinsic library: v1.7.3 (Int64 view of _mm256_loadu_si256, supervisor ruling 11-19); XT_LIBS overrides it for development runs (such a run is never a pass)
LIBS = Path(os.environ.get('XT_LIBS', '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.7.3'))
GATES = []


def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def tree_sha(root, suffixes=None):
    """sha256 over (relative path, sha256) pairs of all regular files below root (sorted)."""
    root = Path(root)
    h = hashlib.sha256()
    for p in sorted(x for x in root.rglob('*') if x.is_file()):
        if suffixes and p.suffix not in suffixes:
            continue
        h.update(str(p.relative_to(root)).encode() + b'\0' + sha_file(p).encode() + b'\n')
    return h.hexdigest()


def run(cmd, cwd=None, log=None, timeout=7200, check=True, env=None):
    t0 = time.time()
    r = subprocess.run([str(c) for c in cmd], cwd=str(cwd) if cwd else None, capture_output=True, text=True, timeout=timeout, env=env)
    out = r.stdout + r.stderr
    if log:
        Path(log).parent.mkdir(parents=True, exist_ok=True)
        Path(log).write_text('$ ' + ' '.join(str(c) for c in cmd) + '\n' + out + '\n[rc=%d, %.0f s]\n' % (r.returncode, time.time() - t0))
    if check and r.returncode != 0:
        raise GateError('command failed rc=%d: %s\n%s' % (r.returncode, ' '.join(str(c) for c in cmd)[:300], out[-1500:]))
    return r.returncode, out


class GateError(Exception):
    pass


def gate(name, status, detail=''):
    GATES.append({'gate': name, 'status': status, 'detail': detail})
    print('[%s] %s %s' % (status, name, detail), flush=True)


def require(cond, msg):
    if not cond:
        raise GateError(msg)


def norm_ws(s):
    return ' '.join(s.split())
