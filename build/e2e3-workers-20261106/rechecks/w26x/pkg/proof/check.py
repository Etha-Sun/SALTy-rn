#!/usr/bin/env python3
"""The only final entry of the E3-35 package (x32-transposec 4x4: NEON tbl128 versus SSE).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in the (empty) run directory.  Gates, in order (the run passes only if all of them pass):
  identity           impl/ equals the pinned XNNPACK files; sources, shim, proof/lowered, proof/coq, strategies and the repository
                     rule tool (v1.15.0 + configs) match ledger.json
  lowering           gcc -E (shim headers) + the pinned rvv_ptr_lower regenerate proof/lowered byte for byte (NEON: X-C config)
  units              signed patches (sha256) -> annotated units (token-identical bodies, only comments added) -> equivalence unit
                     (spec.c::equivalent verbatim + the kernels' contracts); contract identity (name, signature, text)
  qcp                QCP symbolic execution of the three units + StrategyCheck of the two strategy files; B1 scan of every goal file
  coq                Coq libraries, strategy proofs, goal files, proof chunks (generated, Qed) compiled with --jobs workers
  final_check        Module Checked : VC_Correct for every unit (Include of strategy proof + auto + manual chunks)
  print_assumptions  Print Assumptions of every obligation against proof/assumptions-allowlist.txt
  witness            non-emptiness of the Require of spec.c::equivalent (a concrete instance, with Print Assumptions)
  call_closure       every function called (transitively) from equivalent is a proved kernel, a proved helper or an
                     intrinsic / assert whose contract is the one of the reviewed shared library
  difftest           the intrinsic contract libraries (NEON: qemu-aarch64, SSE: native) and the kernels are differentially
                     tested again; the original non-equivalence outside C-022 (block_width = 0) is reproduced on the originals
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
    if os.environ.get('QCP_COQ_FLAGS') and shutil.which('qcp') and shutil.which('coqc'):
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

import units  # noqa: E402
import coqrun  # noqa: E402
import dtest  # noqa: E402
from common import GateError  # noqa: E402

GATES = ['identity', 'lowering', 'units', 'qcp', 'coq', 'final_check', 'print_assumptions', 'witness', 'call_closure', 'difftest']


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--jobs', type=int, required=True)
    ap.add_argument('--run-dir', required=True)
    ap.add_argument('--gates', default=','.join(GATES), help='development only: a partial run never passes (rc=3)')
    ap.add_argument('--units', default='sse,neon,equiv', help='development only: restrict the Coq / QCP gates to some units (partial: rc=3)')
    args = ap.parse_args()
    run_dir = Path(args.run_dir).resolve()
    if run_dir.exists() and any(run_dir.iterdir()):
        sys.exit('run directory must be empty: ' + str(run_dir))
    run_dir.mkdir(parents=True, exist_ok=True)
    selected = args.gates.split(',')
    assert all(g in GATES for g in selected), 'unknown gate'
    ledger = json.loads((PKG / 'ledger.json').read_text())
    status = {'command': sys.argv, 'run_dir': str(run_dir), 'jobs': args.jobs, 'gates': {}, 'started': time.strftime('%Y-%m-%dT%H:%M:%S')}
    context = {'run_dir': run_dir, 'ledger': ledger, 'jobs': args.jobs, 'status': status, 'units': args.units.split(',')}
    table = {
        'identity': lambda: units.gate_identity(ledger),
        'lowering': lambda: units.gate_lowering(run_dir, ledger),
        'units': lambda: units.gate_units(run_dir, ledger),
        'qcp': lambda: coqrun.gate_qcp(context),
        'coq': lambda: coqrun.gate_coq(context),
        'final_check': lambda: coqrun.gate_final_check(context),
        'print_assumptions': lambda: coqrun.gate_print_assumptions(context),
        'witness': lambda: coqrun.gate_witness(context),
        'call_closure': lambda: coqrun.gate_call_closure(context),
        'difftest': lambda: dtest.gate_difftest(context),
    }
    failed = None
    for gate in GATES:
        if gate not in selected:
            status['gates'][gate] = 'skipped'
            continue
        t0 = time.time()
        try:
            detail = table[gate]()
            status['gates'][gate] = {'result': 'pass', 'seconds': round(time.time() - t0), 'detail': detail}
            print('[pass] %s (%.0fs)' % (gate, time.time() - t0), flush=True)
        except (GateError, AssertionError) as e:
            status['gates'][gate] = {'result': 'FAIL', 'seconds': round(time.time() - t0), 'message': str(e)[:4000]}
            print('[FAIL] %s: %s' % (gate, str(e)[:2000]), flush=True)
            failed = gate
            break
        except Exception:
            status['gates'][gate] = {'result': 'ERROR', 'message': traceback.format_exc()[-4000:]}
            print('[ERROR] %s\n%s' % (gate, traceback.format_exc()), flush=True)
            failed = gate
            break
    status['finished'] = time.strftime('%Y-%m-%dT%H:%M:%S')
    complete = set(selected) == set(GATES) and set(args.units.split(',')) == {'sse', 'neon', 'equiv'}
    rc = 1 if failed else (0 if complete else 3)
    status['rc'] = rc
    (run_dir / 'status.json').write_text(json.dumps(status, indent=1) + '\n')
    print('rc=%d (status: %s/status.json)' % (rc, run_dir))
    return rc


if __name__ == '__main__':
    sys.exit(main())
