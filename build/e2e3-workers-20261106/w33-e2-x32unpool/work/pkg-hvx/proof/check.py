#!/usr/bin/env python3
"""The only final entry of the x32-unpool package (E2-22: XNNPACK SSE2 source versus the Hexagon HVX 128-byte target).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in the (empty) run directory.  Gates, in order (the run passes only if all of them pass):
  identity           impl/ equals the pinned XNNPACK files; the rule tool, the contract library files, the Coq sources, strategies,
                     generators and lowered files match the sha256 pins of ledger.json
  lowering           the pinned rule tool (`--isa x86 --do-while-normalise` for the SSE2 source = rule R58, `--isa hvx --do-while-normalise` for the target)
                     regenerates proof/lowered byte for byte
  units              annotated QCP units (kernel bodies keep their tokens: only comments are added) for x86 and HVX,
                     equivalence units (spec.c verbatim + bridge); contract identity kernel unit == proof/bridge/bridge.c ==
                     equivalence unit (token for token, whitespace only) with a mutation self-test of the comparison
  qcp                StrategyCheck of the two strategy files; QCP symbolic execution of the 3 units; B1 scan of every goal file
  coq                libraries, strategy proofs, goal files and generated proofs (real Qed) compiled with --jobs workers
  final_check        Module VC_Correctness : VC_Correct of every unit (strategy proofs included for the kernel units)
  print_assumptions  Print Assumptions of every obligation against proof/assumptions-allowlist.txt (addr_of_arrow_field_inv forbidden)
  witness            non-emptiness of the Require of spec.c::equivalent (a concrete instance; Print Assumptions)
  call_closure       every function reachable from a kernel is a proved body or a contract of the pinned shared library
  difftest           kernels (originals + target) rebuilt and compared on 2 x 20000 cases (native x86, qemu-hexagon v67 and v73), negative control
No `--update*` option exists; status.json records the full command line.
"""
from pathlib import Path
import argparse
import json
import os
import shutil
import sys
import time
import traceback

PROOF = Path(__file__).resolve().parent
PKG = PROOF.parent
sys.path.insert(0, str(PROOF / 'lib'))


def ensure_environment():
    if os.environ.get('QCP_COQ_FLAGS') and shutil.which('qcp') and shutil.which('coqc') and shutil.which('StrategyCheck'):
        return
    if os.environ.get('VEKTO_ENV_REEXEC'):
        sys.exit('QCP environment not available after re-exec')
    for parent in [PKG] + list(PKG.parents):
        script = parent / '.local/qcp/env-exec.sh'
        if script.is_file():
            os.environ['VEKTO_ENV_REEXEC'] = '1'
            os.execv(str(script), [str(script), sys.executable, *sys.argv])
    sys.exit('Cannot find .local/qcp/env-exec.sh')


ensure_environment()

import gates_a  # noqa: E402
import gates_b  # noqa: E402
import dtest  # noqa: E402
import witness  # noqa: E402
from common import GateError  # noqa: E402

GATES = ['identity', 'lowering', 'units', 'qcp', 'coq', 'final_check', 'print_assumptions', 'witness', 'call_closure', 'difftest']


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--jobs', type=int, required=True)
    ap.add_argument('--run-dir', required=True)
    ap.add_argument('--gates', default=','.join(GATES), help='development only: a partial run never passes (rc=3)')
    args = ap.parse_args()
    run_dir = Path(args.run_dir).resolve()
    if run_dir.exists() and any(run_dir.iterdir()):
        sys.exit('run directory must be empty: ' + str(run_dir))
    run_dir.mkdir(parents=True, exist_ok=True)
    selected = args.gates.split(',')
    assert all(g in GATES for g in selected), 'unknown gate'
    ledger = json.loads((PKG / 'ledger.json').read_text())
    status = {'command': [sys.executable] + sys.argv, 'run_dir': str(run_dir), 'jobs': args.jobs, 'gates': {},
              'started': time.strftime('%Y-%m-%dT%H:%M:%S'), 'check_py_sha256': gates_a.sha_file(Path(__file__))}
    context = {'run_dir': run_dir, 'ledger': ledger, 'jobs': args.jobs, 'status': status, 'commands': []}
    table = {
        'identity': gates_a.gate_identity,
        'lowering': gates_a.gate_lowering,
        'units': gates_a.gate_units,
        'qcp': gates_b.gate_qcp,
        'coq': gates_b.gate_coq,
        'final_check': gates_b.gate_final_check,
        'print_assumptions': gates_b.gate_print_assumptions,
        'witness': witness.gate_witness,
        'call_closure': gates_b.gate_call_closure,
        'difftest': dtest.gate_difftest,
    }
    failed = None
    for gate in GATES:
        if gate not in selected:
            status['gates'][gate] = 'skipped'
            continue
        t0 = time.time()
        try:
            detail = table[gate](context)
            status['gates'][gate] = {'result': 'pass', 'seconds': round(time.time() - t0), 'detail': detail}
            print('[pass] %s (%.0fs)' % (gate, time.time() - t0), flush=True)
        except (GateError, AssertionError) as e:
            status['gates'][gate] = {'result': 'FAIL', 'seconds': round(time.time() - t0), 'message': str(e)[:4000]}
            print('[FAIL] %s: %s' % (gate, str(e)[:2500]), flush=True)
            failed = gate
            break
        except Exception:
            status['gates'][gate] = {'result': 'ERROR', 'message': traceback.format_exc()[-4000:]}
            print('[ERROR] %s\n%s' % (gate, traceback.format_exc()), flush=True)
            failed = gate
            break
    status['finished'] = time.strftime('%Y-%m-%dT%H:%M:%S')
    complete = set(selected) == set(GATES)
    rc = 1 if failed else (0 if complete else 3)
    status['rc'] = rc
    status['commands'] = context['commands']
    (run_dir / 'status.json').write_text(json.dumps(status, indent=1) + '\n')
    print('rc=%d (status: %s/status.json)' % (rc, run_dir))
    return rc


if __name__ == '__main__':
    sys.exit(main())
