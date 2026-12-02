#!/usr/bin/env python3
"""coqc with the QCP coq flags (needs QCP_COQ_FLAGS from env-exec.sh).  usage: coqc_wrap.py [-Q dir ns]... file.v"""
import json
import os
import subprocess
import sys

flags = json.load(open(os.environ["QCP_COQ_FLAGS"]))["flags"]
i = flags.index("coqc") + 1
extra = sys.argv[1:]
sys.exit(subprocess.call(flags[:i] + extra[:-1] + flags[i:] + [extra[-1]]))
