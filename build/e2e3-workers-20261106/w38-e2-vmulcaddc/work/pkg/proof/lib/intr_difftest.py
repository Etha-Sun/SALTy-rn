"""Re-run, inside proof/check.py, the differential tests of the unified intrinsic library against the real instructions and check
that every intrinsic the two kernels use is covered with zero mismatches.

RVV   library driver rvv/difftest/run_dt.py at VLEN 128, 256, 512: cases are executed by qemu-riscv64 7.2 and 11.1.3 (and 7.2 with the
      all-ones tail/mask policy); Coq data+checker files are regenerated and compiled (vm_compute: the named list function of
      RvvModel.v equals the hardware result bit for bit); the driver's exit code must be 0 and its summary must show cases for each
      used operation.
x86   library driver x86/difftest/gen.py (register-level operations, native gcc and clang x -O0/-O2/-O3) and gen_mem.py (memory
      operations with guard pages and frame checks); the Coq files DiffReg_*.v / DiffMem_0.v are regenerated and compiled.
Nothing is read from earlier outputs."""
import concurrent.futures as cf
import json
import re
import subprocess
import sys
from pathlib import Path

VLENS = (128, 256, 512)


def run(R, W, lib, C, used, out, jobs):
    out.mkdir(parents=True)
    ws = out / 'ws'
    R.execute(['bash', lib / 'gate/mkws.sh', lib, ws], 'dt-mkws', 600)
    res = {}
    # ---------------------------------------------------------------- RVV
    dtdir = ws / 'rvvws/lib/rvv/difftest'
    binary = out / 'rvvbin'
    R.execute(['bash', dtdir / 'build_dt.sh', binary], 'dt-rvv-build', 1800, cwd=dtdir)
    for v in VLENS:
        R.execute([sys.executable, '-I', dtdir / 'run_dt.py', '--vlen', v, '--run-dir', out / ('rvv%d' % v), '--binary', binary / 'rvv_dt',
                   '--jobs', jobs], 'dt-rvv%d' % v, 7200, cwd=dtdir)
        s = json.loads((out / ('rvv%d' % v) / 'summary.json').read_text())
        assert not s['errors'] and s['coq_failures'] == 0 and s['qemu72_equals_qemu1113'] and s['tail_policy_diffs'] == 0, (v, s['errors'])
        miss = [n for n in used['rvv'] if s['cases_per_op'].get(n, 0) == 0]
        assert not miss, 'RVV intrinsics without differential cases at VLEN %d: %s' % (v, miss)
        res['rvv%d' % v] = dict(cases=s['cases'], ops=s['ops'], coq_files=s['coq_files'], retries=s['retries'],
                                used_ops={n: s['cases_per_op'][n] for n in used['rvv']}, negative_controls=len(s['negative_controls']))
    # ---------------------------------------------------------------- x86
    xdir = ws / 'x86ws/lib/x86'
    base = ['coqc', *json.loads(Path(__import__('os').environ['QCP_COQ_FLAGS']).read_text())['flags'][2:], '-Q', C / 'x86', 'X86Lib']

    def coqc_in(d, f, label):
        return R.execute([*base, '-Q', d, 'X86Lib', f], label, 3600, cwd=d)

    DR = out / 'x86reg'
    R.execute([sys.executable, xdir / 'difftest/gen.py', DR, '--n', '150'], 'dt-x86-reg-gen', 7200, cwd=xdir)
    summ = json.loads((DR / 'diff_summary.json').read_text())
    inc = {k: v['det_inconsistent'] for k, v in summ.items() if v['det_inconsistent']}
    assert not inc, 'deterministic disagreement: %s' % inc
    (DR / 'DiffBase.v').write_bytes((xdir / 'difftest/DiffBase.v').read_bytes())
    coqc_in(DR, DR / 'DiffBase.v', 'dt-x86-diffbase')
    files = sorted(p.name for p in DR.glob('DiffReg_*.v'))
    with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(coqc_in, DR, DR / f, 'dt-x86-reg-%s' % f[:-2]) for f in files]
        for fu in futs:
            fu.result()
    miss = [n for n in used['x86_reg'] if summ.get(n, {}).get('observations', 0) == 0]
    assert not miss, 'x86 register intrinsics without observations: %s' % miss
    DM = out / 'x86mem'
    R.execute([sys.executable, xdir / 'difftest/gen_mem.py', DM], 'dt-x86-mem-gen', 7200, cwd=xdir)
    (DM / 'DiffBase.v').write_bytes((xdir / 'difftest/DiffBase.v').read_bytes())
    coqc_in(DM, DM / 'DiffBase.v', 'dt-x86-mem-diffbase')
    coqc_in(DM, DM / 'DiffMem_0.v', 'dt-x86-mem-check')
    memlog = (R.rd / 'logs/dt-x86-mem-gen.log').read_text()
    assert 'frame violations: []' in memlog, 'frame violations in the memory difftest'
    memtext = (DM / 'DiffMem_0.v').read_text()
    miss = [f for f in used['x86_mem_functions'] if not re.search(r'\b%s\b' % re.escape(f), memtext)]
    assert not miss, 'x86 memory functions not exercised in DiffMem_0.v: %s' % miss
    res['x86'] = dict(register_ops=len(summ), register_files=len(files), observations=sum(v['observations'] for v in summ.values()),
                      used_register_ops={n: summ[n]['observations'] for n in used['x86_reg']}, memory_functions=used['x86_mem_functions'])
    return res
