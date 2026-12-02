"""Locate installed, pinned compiler/verifier executables; no work artifacts."""
import os
import json
import hashlib
from functools import lru_cache
from pathlib import Path

@lru_cache(maxsize=1)
def toolchain_root():
    candidates=[]
    if os.environ.get('VEKTO_TOOLCHAIN_ROOT'):
        candidates.append(Path(os.environ['VEKTO_TOOLCHAIN_ROOT']))
    candidates.extend(Path(__file__).resolve().parents)
    # Default installation on this server. Relocation does not require the
    # original work directory; other installations can set the variable above.
    candidates.append(Path('/srv/home/yuechunsun/tools/lean'))
    for p in candidates:
        if (p/'.local/qcp/env-exec.sh').is_file() and (p/'research/sol-pipeline-comparison-20261030/tools/ziglang/zig').is_file():
            ledger=Path(__file__).resolve().parents[2]/'ledger.json'
            pins=json.loads(ledger.read_text()).get('installed_tool_pins',{})
            for relative,expected in pins.items():
                actual=hashlib.sha256((p/relative).read_bytes()).hexdigest()
                if actual!=expected:raise RuntimeError('Installed tool differs from pinned hash: '+relative)
            return p
    raise RuntimeError('Set VEKTO_TOOLCHAIN_ROOT to the installed QCP/Zig toolchains')
