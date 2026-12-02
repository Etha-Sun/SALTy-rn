#!/usr/bin/env python3
"""Coq compiler wrapper: process limits only, no tactic timeout."""
import json
import os
from pathlib import Path
import sys

ROOT = Path('/srv/home/yuechunsun/tools/lean')
flags = json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
command = ['timeout', '900', 'prlimit', '--as=34359738368', '--',
           str(ROOT/'.local/qcp/env-exec.sh'), *flags, *sys.argv[1:]]
os.execvp(command[0], command)
