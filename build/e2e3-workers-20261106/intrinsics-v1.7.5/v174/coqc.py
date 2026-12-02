#!/usr/bin/env python3
import json, os, sys
from pathlib import Path
# Explicit configured QCP installation, independent of package location.
p=Path(os.environ.get('VEKTO_QCP_HOME','/srv/home/yuechunsun/tools/lean/.local/qcp'))
cmd=[str(p/'env-exec.sh')]+json.loads((p/'runtime/coq-flags.json').read_text())['flags'][1:]+sys.argv[1:]
os.execv(cmd[0],cmd)
