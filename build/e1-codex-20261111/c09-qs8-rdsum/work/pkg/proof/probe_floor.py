#!/usr/bin/env python3
"""Check the frozen floor call's C conversion against the published contract.

This is a frontend diagnostic, never a whole-kernel proof. Nonzero is required
even if symbolic execution succeeds, because no generated VC is proved here.
"""
import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path
from environment import repo_root

P = Path(__file__).resolve().parents[1]
R = repo_root(P)
L = R / 'build/e2e3-workers-20261106/intrinsics-v1.6.7'
a = argparse.ArgumentParser(description=__doc__)
a.add_argument('--run-dir', required=True)
a.add_argument('--lowered', required=True)
args = a.parse_args()
D = Path(args.run_dir).resolve()
D.mkdir(parents=True, exist_ok=False)
lowered=Path(args.lowered).resolve()
assignment=__import__('re').search(r'int num_batches = qcp_floor_u64\([^;]+;',lowered.read_text()).group()
source = '''typedef unsigned long long size_t;
#include "LIBRARY/common/common_contracts.h"
int batch_count(size_t rows)
/*@ Require 0 < rows && rows <= 16777216 && emp
    Ensure __return == (rows@pre+251)/252 && emp */
{
  ASSIGNMENT
  return num_batches;
}
'''.replace('LIBRARY', str(L)).replace('ASSIGNMENT',assignment)
(D / 'count.c').write_text(source)
commands = [
    ['cc', '-E', '-CC', '-P', str(D / 'count.c'), '-o', str(D / 'flat.c')],
    ['timeout', '--kill-after=5s', '120', 'prlimit', '--as=17179869184', '--',
     str(R / '.local/qcp/env-exec.sh'), 'qcp', '--arch=64', '--endian=little',
     '--no-exec-info', '--input-file=' + str(D / 'flat.c'),
     '--coq-output-dir=' + str(D), '--coq-logic-path=FloorCount'],
]
records = []
rc = 0
for i, cmd in enumerate(commands):
    start = time.monotonic()
    r = subprocess.run(cmd, capture_output=True, text=True)
    log = r.stdout + r.stderr
    (D / ('step-' + str(i) + '.log')).write_text(log)
    rc = r.returncode
    records.append(dict(command=cmd, rc=rc, seconds=time.monotonic() - start))
    if rc:
        break
blocked = rc != 0 and 'unexpected function argument type' in log and 'fp64' in log
status = dict(command=[sys.executable, *sys.argv], records=records, partial=True,
              whole_kernel_verified=False, rc=1 if rc else 3,
              frontend_generation_passed=rc == 0,
              fp64_to_int_type_error=blocked,
              contract_sha256=hashlib.sha256((L / 'common/common_contracts.h').read_bytes()).hexdigest())
(D / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
print('frontend generation:', rc, 'fp64 to int type error:', blocked)
sys.exit(status['rc'])
