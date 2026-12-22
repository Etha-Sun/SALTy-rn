#!/usr/bin/env python3
"""Run one existing rule fixture in an isolated process (for the 32-worker gate)."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import rule_tests as RT
index=int(sys.argv[1]); work=Path(sys.argv[2]);work.mkdir(parents=True,exist_ok=True)
c=RT.CASES[index]
try:
    ok,info=RT.run_case(*c,work)
except Exception as ex:
    ok,info=False,repr(ex)
print('PASS' if ok else 'FAIL',c[0],'' if ok else info,flush=True)
print(f'{int(ok)}/1 cases as expected',flush=True)
sys.exit(0 if ok else 1)
