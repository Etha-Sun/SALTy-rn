#!/usr/bin/env python3
"""Create the verbatim copies + BUILD.json of the cross-check directories W07, W22, W08 (worker B)."""
import hashlib, json, os, shutil
HERE = os.path.dirname(os.path.abspath(__file__))
SPEC = {
    'W07': dict(base='w07-e2-qs8vprelu/work/pkg-v3/',
                files=[('proof/bridge/PreluCore.v', 'pkg/PreluCore.v'), ('contracts/rvv/RvvLanes.v', 'pkg/RvvLanes.v')],
                logical=[['pkg', 'PreluSpec']], order=['pkg/PreluCore.v', 'pkg/RvvLanes.v']),
    'W22': dict(base='w22-e3-f32qs8cvt/work/pkg-v3/',
                files=[('proof/bridge/lanes/LaneBase.v', 'pkg/LaneBase.v'), ('proof/bridge/lanes/CvtOps.v', 'pkg/CvtOps.v'),
                       ('proof/bridge/lanes/RvvLanes.v', 'pkg/RvvLanes.v'), ('proof/bridge/lanes/RvvLists.v', 'pkg/RvvLists.v'), ('proof/bridge/lanes/Vsetvl.v', 'pkg/Vsetvl.v')],
                logical=[['pkg', 'CvtLanes']], order=['pkg/LaneBase.v', 'pkg/CvtOps.v', 'pkg/RvvLanes.v', 'pkg/RvvLists.v', 'pkg/Vsetvl.v']),
    'W08': dict(base='w08-e2-f32ibilinear/work/pkg-v3/',
                files=[('proof/bridge/IbSpec/IbSpec.v', 'pkg/IbSpec/IbSpec.v'), ('shim/rvv/RvvLanes.v', 'pkg/shim/RvvLanes.v')],
                logical=[['pkg/IbSpec', 'IbSpec'], ['pkg/shim', 'IbShim']], order=['pkg/IbSpec/IbSpec.v', 'pkg/shim/RvvLanes.v']),
}
B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
for pkg, s in SPEC.items():
    d = os.path.join(HERE, pkg)
    srcs = []
    for orig, cp in s['files']:
        os.makedirs(os.path.dirname(os.path.join(d, cp)), exist_ok=True)
        shutil.copyfile(B + s['base'] + orig, os.path.join(d, cp))
        srcs.append(dict(copy=cp, original=s['base'] + orig, sha256=hashlib.sha256(open(os.path.join(d, cp), 'rb').read()).hexdigest()))
    old = {}
    bj = os.path.join(d, 'BUILD.json')
    xc = ['XCB_Common.v'] + (['XCB_FpOfZ.v'] if pkg == 'W07' else []) + ['XC_%s.v' % pkg]
    shutil.copyfile(os.path.join(HERE, 'XCB_FpOfZ.v'), os.path.join(d, 'XCB_FpOfZ.v')) if pkg == 'W07' else None
    shutil.copyfile(os.path.join(HERE, 'XCB_Common.v'), os.path.join(d, 'XCB_Common.v'))
    json.dump(dict(package=pkg, sources=srcs, logical=s['logical'], order=s['order'], xc=xc), open(bj, 'w'), indent=1)
print('ok')
