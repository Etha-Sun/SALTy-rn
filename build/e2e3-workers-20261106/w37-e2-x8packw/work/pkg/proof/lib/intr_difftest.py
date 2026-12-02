"""Re-run, inside proof/check.py, the differential tests of the unified intrinsic library against the real instructions and check that
every named Coq function of the intrinsic contracts the two kernels use occurs in the regenerated data (with zero mismatches).

RVV     library driver rvv/difftest/run_dt.py at VLEN 128, 256, 512: cases are executed by qemu-riscv64 7.2 and 11.1.3 (and 7.2 with the
        all-ones tail/mask policy); Coq data+checker files are regenerated and compiled (vm_compute: the named list function of
        RvvModel.v equals the hardware result bit for bit); the driver's exit code must be 0.
x86     library driver x86/difftest/gen.py (register-level operations, native gcc and clang x -O0/-O2/-O3) and gen_mem.py (memory
        operations with guard pages and frame checks); the Coq files DiffReg_*.v / DiffMem_0.v are regenerated and compiled.
common  common/gen_common_v170.py: the ORIGINAL unaligned_load_u64 body (XNNPACK unaligned.h) is executed at byte offsets 0..8 and
        compared with le_word (COMMON-RULES audit 11-09, item 6); common/gen_common_v171.py: qcp_conv_u64_s64 compiled by gcc/clang
        for x86-64, riscv64, aarch64, hexagon and run under qemu; every output is checked in Coq (vm_compute).
Nothing is read from earlier outputs."""
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
from pathlib import Path

VLENS = (128, 256, 512)
TOKEN = re.compile(r'\b(?:x86|le|rv|rvv|conv|mc)_\w+')
LIB_MARK = 'intrinsic (library header)'
PREDICATE = re.compile(r'_(full|undef|disjoint)$')


def contracts_of(header, name):
    return [m.group(1) for m in re.finditer(r'\b%s\s*\([^;{}]*?\)\s*(/\*@.*?\*/)' % re.escape(name), header, re.S)]


def tokens_missing(header, names, data_text):
    """every named Coq function in the Ensure part of a used library contract must occur in the regenerated difftest data"""
    missing = []
    for n in names:
        cs = contracts_of(header, n)
        assert cs, 'no contract text for ' + n
        for c in cs:
            c = c.split('Ensure', 1)[1] if 'Ensure' in c else c
            for t in sorted(set(TOKEN.findall(c))):
                if PREDICATE.search(t):      # resource predicates (rv_sliced_full, ...) describe the memory footprint, they compute no instruction result
                    continue
                if t not in data_text:
                    missing.append((n, t))
    return missing


def run(R, W, lib, C, closure, used, out, jobs, flags, qmap, repo):
    out.mkdir(parents=True)
    ws = out / 'ws'
    R.execute(['bash', lib / 'gate/mkws.sh', lib, ws], 'dt-mkws', 600)
    res = {}
    intrinsics = {v: sorted(n for n, p in closure['rvv%d' % v].items() if p == LIB_MARK) for v in VLENS}
    intrinsics['x86'] = sorted(n for n, p in closure['x86'].items() if p == LIB_MARK)
    assert sorted(used['rvv']) == intrinsics[128] == intrinsics[256] == intrinsics[512], (used['rvv'], intrinsics)
    assert sorted(used['x86']) == intrinsics['x86'], (used['x86'], intrinsics['x86'])
    # ---------------------------------------------------------------- RVV
    dtdir = ws / 'rvvws/lib/rvv/difftest'
    binary = out / 'rvvbin'
    R.execute(['bash', dtdir / 'build_dt.sh', binary], 'dt-rvv-build', 1800, cwd=dtdir)
    rvv_data = {}
    for v in VLENS:
        R.execute([sys.executable, '-I', dtdir / 'run_dt.py', '--vlen', v, '--run-dir', out / ('rvv%d' % v), '--binary', binary / 'rvv_dt',
                   '--jobs', jobs], 'dt-rvv%d' % v, 7200, cwd=dtdir)
        s = json.loads((out / ('rvv%d' % v) / 'summary.json').read_text())
        assert not s['errors'] and s['coq_failures'] == 0 and s['qemu72_equals_qemu1113'] and s['tail_policy_diffs'] == 0, (v, s['errors'])
        rvv_data[v] = ''.join(p.read_text() for p in (out / ('rvv%d' % v) / 'coq').glob('Dt*.v'))
        miss = [n for n in used['rvv'] if s['cases_per_op'].get(n, 0) == 0]
        assert not miss, 'RVV intrinsics without differential cases at VLEN %d: %s' % (v, miss)
        header = (W / ('contracts/unified/rvv/rvv_contracts_vlen%d.h' % v)).read_text() + '\n' + (W / ('contracts/unified/rvv/rvv_sliced_contracts_vlen%d.h' % v)).read_text()
        tm = tokens_missing(header, used['rvv'], rvv_data[v])
        assert not tm, 'named Coq functions of used RVV contracts without data at VLEN %d: %s' % (v, tm[:8])
        res['rvv%d' % v] = dict(cases=s['cases'], ops=s['ops'], coq_files=s['coq_files'], retries=s['retries'],
                                used_ops={n: s['cases_per_op'][n] for n in used['rvv']}, negative_controls=len(s['negative_controls']))
    # ---------------------------------------------------------------- x86
    xdir = ws / 'x86ws/lib/x86'
    base = ['coqc', *flags, '-Q', C / 'x86', 'X86Lib']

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
    DM = out / 'x86mem'
    R.execute([sys.executable, xdir / 'difftest/gen_mem.py', DM], 'dt-x86-mem-gen', 7200, cwd=xdir)
    (DM / 'DiffBase.v').write_bytes((xdir / 'difftest/DiffBase.v').read_bytes())
    coqc_in(DM, DM / 'DiffBase.v', 'dt-x86-mem-diffbase')
    coqc_in(DM, DM / 'DiffMem_0.v', 'dt-x86-mem-check')
    memlog = (R.rd / 'logs/dt-x86-mem-gen.log').read_text()
    assert 'frame violations: []' in memlog, 'frame violations in the memory difftest'
    # common helpers: the original bodies
    DC = out / 'common'
    cbase = ['coqc', *flags, '-Q', C / 'common', 'CommonLib']
    R.execute([sys.executable, ws / 'x86ws/lib/common/gen_common_v170.py', DC / 'v170', repo / 'benchmark/XNNPACK'], 'dt-common-v170-gen', 7200, cwd=ws / 'x86ws/lib/common')
    R.execute([sys.executable, ws / 'x86ws/lib/common/gen_common_v171.py', DC / 'v171', repo], 'dt-common-v171-gen', 7200, cwd=ws / 'x86ws/lib/common')
    for d in ('v170', 'v171'):
        for f in sorted((DC / d).glob('Diff*.v')):
            R.execute([*cbase, '-Q', DC / d, 'CommonLib', f], 'dt-common-%s-%s' % (d, f.stem), 3600, cwd=DC / d)
    xdata = ''.join(p.read_text() for p in list(DR.glob('Diff*.v')) + list(DM.glob('Diff*.v')) + list((DC / 'v170').glob('Diff*.v')) + list((DC / 'v171').glob('Diff*.v')))
    header = ''.join((W / 'contracts/unified' / f).read_text() + '\n' for f in ('x86/x86_contracts.h', 'x86/x86_named_contracts.h', 'common/common_contracts.h',
                                                                                'common/common_contracts_v170.h', 'common/common_contracts_v171.h'))
    names = [n for n in used['x86'] if n != 'qcp_copy___m256i']
    tm = tokens_missing(header, names, xdata)
    assert not tm, 'named Coq functions of used x86/common contracts without data: %s' % tm[:8]
    regs = [n for n in names if n.startswith('qcpo__')]
    missing_reg = [n for n in regs if n[len('qcpo_'):].lstrip('_') not in summ and not re.search(r'loadu|storeu', n)]
    assert not missing_reg, 'x86 register intrinsics not in the register harness: %s' % missing_reg
    res['x86'] = dict(register_ops=len(summ), register_files=len(files), observations=sum(v['observations'] for v in summ.values()),
                      used_register_ops={n: summ[n[len('qcpo_'):].lstrip('_')]['observations'] for n in regs if n[len('qcpo_'):].lstrip('_') in summ},
                      used_names=names, not_instructions=['qcp_copy___m256i (register copy of the QCP register model)'])
    return res
