#!/usr/bin/env python3
"""Replay aid for R41: regenerate the builtin -> intrinsic-macro table exactly as the tool does (r41_table over the
x86 configuration, `clang -E -dM` of an empty unit with the first profile's -include headers) and print it as JSON,
together with the sha256 of every header that the probe unit includes (taken from the preprocessor's line markers).
usage: r41_table_dump.py [--config config.json] > r41-table.json"""
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import rvv_ptr_lower as T  # noqa: E402

cfgp = Path(sys.argv[sys.argv.index("--config") + 1]) if "--config" in sys.argv else HERE / "config.json"
cfg = T.cfg_for(json.loads(cfgp.read_text()), "x86")
table = T.r41_table(cfg, None)
with tempfile.TemporaryDirectory(prefix="r41_probe_") as pd:
    probe = Path(pd) / "r41-probe.c"
    probe.write_text("")
    cmd = [c for c in T.clang_command(cfg, cfg["profile_order"][0], probe, False) if c != "-fsyntax-only"]
    cmd[-1:-1] = ["-E"]
    p = subprocess.run(cmd, capture_output=True, text=True, env=T.clang_env())
headers = sorted({m.group(1) for m in re.finditer(r'(?m)^# \d+ "([^"<][^"]*)"', p.stdout)} - {str(probe)})


def rel(h):
    for base, tag in ((HERE, "@tool/"), (T.REPO, "")):
        if h.startswith(str(base) + "/"):
            return tag + h[len(str(base)) + 1:]
    return h


sha = {rel(h): hashlib.sha256(Path(h).read_bytes()).hexdigest() for h in headers if Path(h).is_file()}
json.dump({"config": cfgp.name, "profile": cfg["profile_order"][0], "headers": sha,
           "table": {b: {"macro": v[0], "result_type": v[1], "params": v[2], "prototype": v[3]} for b, v in sorted(table.items())}},
          sys.stdout, indent=1, sort_keys=True)
print()
