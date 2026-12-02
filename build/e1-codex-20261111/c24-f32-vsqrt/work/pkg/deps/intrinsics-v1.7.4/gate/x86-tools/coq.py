#!/usr/bin/env python3
"""coqc wrapper: python3 tools/coq.py [-Q dir ns]... file.v   (uses QCP 2.1.4 / Coq 8.20.1 flags; timeout 1800 s)"""
import json, subprocess, sys, os
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))
flags = FL['flags']
args = sys.argv[1:]
cmd = [ENV] + flags + args
r = subprocess.run(cmd, cwd=os.getcwd(), timeout=1800)
sys.exit(r.returncode)
