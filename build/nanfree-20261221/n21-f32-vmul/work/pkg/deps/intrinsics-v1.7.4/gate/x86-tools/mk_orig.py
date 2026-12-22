#!/usr/bin/env python3
"""Copy the Coq lane libraries of the approved x86 packages into scratch/orig/<pkg>/<namespace>/ (the originals stay
untouched) and compile them in dependency order.  Used only for phase-1 probes (evaluating the packages' own
definitions with vm_compute against real hardware)."""
import os, shutil, subprocess, sys, json
from concurrent.futures import ThreadPoolExecutor
W = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']

L = lambda root, ns, files: [(root, ns, f) for f in files]
PK = {
 'W02': ('w02-avx-probe/work/e3-22-v3/', L('contracts/x86/lanes/', 'X86Lanes', ['LaneBase', 'AvxLanes', 'AvxLists'])),
 'W10': ('w10-e2-f32vsigmoid/work/f32-vsigmoid-v3/', L('proof/bridge/Lanes/', 'SigLanes', ['LaneBase', 'AvxLanes', 'AvxLists'])),
 'W24': ('w24-e3-vsqrt/work/', L('contracts/x86/lanes/', 'X86Lanes', ['LaneBase', 'AvxLanes', 'AvxLists'])),
 'W27': ('w27-e3-vcmul/work/', L('contracts/x86/lanes/', 'X86Lanes', ['LaneBase', 'AvxLanes', 'AvxLists'])),
 'W15': ('w15-e3-vcopysign/work/relocate-test/', L('contracts/coq/AvxX/', 'AvxX', ['LaneBase', 'AvxLanes', 'AvxLists'])),
 'W09': ('w09-e2-f32velu/work/', L('x86/contracts/avx2/', 'VektoAvx2', ['Lanes'])),
 'W16': ('w16-e3-qs8f32cvt/work/pkg-v3/', L('proof/bridge/lanes/', 'VcvtLanes', ['LaneBase', 'FpCompute', 'LaneLists', 'AvxLanes'])),
 'W21': ('w21-e3-f32rmax-avx/work/pkg-v3/', L('proof/bridge/RmaxF32/', 'RmaxF32', ['LaneBase', 'Core']) + L('contracts/x86/', 'X86Lanes', ['AvxLists'])),
 'W07': ('w07-e2-qs8vprelu/work/pkg-v3/', L('proof/bridge/', 'PreluSpec', ['PreluCore']) + L('contracts/x86/', 'X86Contracts', ['X86Lanes', 'X86Lists'])),
 'W12': ('w12-e3-vclamp/work/pkg-v3/', L('proof/bridge/VclampSpec/', 'VclampSpec', ['VclampSpec']) + L('contracts/avx/', 'AvxM', ['AvxModel'])),
 'W06': ('w06-e2-x8lut/work/pkg-v3/', L('contracts/', 'AvxL', ['AvxModel', 'AvxLists'])),
 'W08': ('w08-e2-f32ibilinear/work/pkg-v3/', L('proof/bridge/IbSpec/', 'IbSpec', ['IbSpec']) + L('shim/x86/', 'IbSseLib', ['SseLanes'])),
}


def build(pk):
    root, files = PK[pk]
    base = os.path.join(HERE, 'scratch', 'orig', pk)
    os.makedirs(base, exist_ok=True)
    nss = sorted(set(ns for _, ns, _ in files))
    for _, ns, f in files:
        os.makedirs(os.path.join(base, ns), exist_ok=True)
    qs = []
    for ns in nss:
        qs += ['-Q', os.path.join(base, ns), ns]
    log = open(os.path.join(HERE, 'logs', 'mk_orig_%s.log' % pk), 'w')
    for src, ns, f in files:
        dst = os.path.join(base, ns, f + '.v')
        shutil.copy(W + root + src + f + '.v', dst)
        cmd = [ENV] + FL + qs + [dst]
        r = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, timeout=1800)
        log.write('%s %s rc=%d\n' % (ns, f, r.returncode))
        log.flush()
        if r.returncode:
            return pk, 'FAIL ' + f
    return pk, 'ok'


if __name__ == '__main__':
    which = sys.argv[1:] or list(PK)
    with ThreadPoolExecutor(8) as ex:
        for r in ex.map(build, which):
            print(*r)
