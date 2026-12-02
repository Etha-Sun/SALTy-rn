"""Gate difftest of proof/check.py.

Kernel level: the ORIGINAL x86 SSE2 kernel, the original scalar kernel (native x86 and Hexagon under qemu-hexagon) and the frozen HVX target (qemu 7.2 v67 and 11.1.3 v73)
(qemu, VLEN 128/256/512, tail/mask undisturbed and all-ones) are rebuilt from impl/ and run on the same cases (difftest/harness.c:
windows equal / overlapping / disjoint inside one backing buffer, guard pages, in-harness reference model).  All outputs must be
byte-identical and free of BAD flags; the output digests must equal ledger.json::difftest_expected.  Negative control: the three
mutants of the target must be detected.

Intrinsic contract libraries: the shared unified library (contracts/lib, sha256-pinned in ledger.json) carries its own differential
tests and gate (intrinsics-v1.7.0/gate/run-gates.sh); they are NOT re-run here (stated in ledger.json and REPORT.md)."""
from pathlib import Path
import hashlib
import os
import re

from common import PKG, GateError, repo_root, require, run


def gate_difftest(context):
    run_dir = context['run_dir']
    root = repo_root()
    env = dict(os.environ, VEKTO_REPO=str(root))
    ledger = context['ledger']
    exp = ledger['difftest_expected']
    out = run_dir / 'difftest' / 'kernels'
    seeds = [str(s) for s in exp['seeds']]
    cmd = ['bash', PKG / 'difftest/build_run.sh', out, exp['cases_per_seed']] + seeds
    rc, text = run(cmd, env=env, log=run_dir / 'logs' / 'difftest.log', check=False, timeout=7200, record=context['commands'])
    require(rc == 0 and 'difftest rc=0' in text, 'kernel difftest failed:\n' + text[-3000:])
    files = {}
    for seed in seeds:
        ref = out / ('s%s.x86_sse2.txt' % seed)
        lines = ref.read_text().splitlines()
        require(len(lines) == int(exp['cases_per_seed']), 'unexpected number of cases for seed ' + seed)
        files[seed] = {'cases': len(lines), 'md5': hashlib.md5(ref.read_bytes()).hexdigest()}
        require(files[seed]['md5'] == exp['md5'][seed], 'output digest of seed %s differs from the recorded one' % seed)
    summary = [l for l in text.splitlines() if 'identical-to-x86_sse2' in l]
    require(len(summary) == len(seeds) * exp['files_per_seed'], 'expected %d comparison lines, got %d' % (len(seeds) * exp['files_per_seed'], len(summary)))
    require(all('identical-to-x86_sse2=yes' in l and 'BAD-flags=0' in l for l in summary), 'a comparison line is not identical / BAD-free')
    # negative control
    rc, ntext = run(['bash', PKG / 'difftest/negctl.sh', run_dir / 'difftest' / 'negctl', exp['negctl_cases']], env=env, log=run_dir / 'logs' / 'negctl.log',
                    check=False, timeout=3600, record=context['commands'])
    require(rc == 0 and ntext.count('detected') == 3 and 'NOT DETECTED' not in ntext, 'negative control failed:\n' + ntext[-1500:])
    compile_cmds = (out / 'commands.txt').read_text().splitlines()
    return {'seeds': files, 'comparisons': len(summary), 'negative_control_mutants_detected': 3, 'compile_commands': compile_cmds,
            'original_conclusion': 'x86 SSE2 original, scalar original and the HVX target agree on every tested case inside the conditions; '
                                   'no original non-equivalence exists inside them (outside them the kernels have undefined behaviour)'}
