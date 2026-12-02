#!/usr/bin/env python3
"""Create the verbatim copies + BUILD.json of the cross-check directories W04, W17, W14 (worker A)."""
import hashlib, json, os, shutil
HERE = os.path.dirname(os.path.abspath(__file__))
SPEC = {
    'W04': dict(base='w04-e3-s8rmax/work/pkg-v3/',
                files=[('proof/bridge/RmaxSpec.v', 'pkg/RmaxSpec/RmaxSpec.v'), ('proof/coq/RmaxRvv/Lanes.v', 'pkg/RmaxRvv/Lanes.v')],
                logical=[['pkg/RmaxSpec', 'RmaxSpec'], ['pkg/RmaxRvv', 'RmaxRvv']],
                order=['pkg/RmaxSpec/RmaxSpec.v', 'pkg/RmaxRvv/Lanes.v']),
    'W17': dict(base='w17-e3-rminmax-family/work/pkg-v3/',
                files=[('lib/coq/Vspec.v', 'pkg/VekLib/Vspec.v'), ('lib/coq/RvvLanes.v', 'pkg/VekLib/RvvLanes.v')],
                logical=[['pkg/VekLib', 'VekLib']], order=['pkg/VekLib/Vspec.v', 'pkg/VekLib/RvvLanes.v']),
    'W14': dict(base='w14-e3-f32rmax/work/pkg-v3/',
                files=[('proof/bridge/RmaxF32/LaneBase.v', 'pkg/RmaxF32/LaneBase.v'), ('proof/bridge/RmaxF32/Core.v', 'pkg/RmaxF32/Core.v'),
                       ('contracts/rvv/RvvLanes.v', 'pkg/RvvLib/RvvLanes.v')],
                logical=[['pkg/RmaxF32', 'RmaxF32'], ['pkg/RvvLib', 'RvvLib']],
                order=['pkg/RmaxF32/LaneBase.v', 'pkg/RmaxF32/Core.v', 'pkg/RvvLib/RvvLanes.v']),
}
B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
for pkg, s in SPEC.items():
    d = os.path.join(HERE, pkg)
    srcs = []
    for orig, cp in s['files']:
        os.makedirs(os.path.dirname(os.path.join(d, cp)), exist_ok=True)
        shutil.copyfile(B + s['base'] + orig, os.path.join(d, cp))
        srcs.append(dict(copy=cp, original=s['base'] + orig, sha256=hashlib.sha256(open(os.path.join(d, cp), 'rb').read()).hexdigest()))
    os.makedirs(os.path.join(d, 'xc'), exist_ok=True)
    shutil.copyfile(os.path.join(HERE, 'XcList.v'), os.path.join(d, 'xc', 'XcList.v'))
    json.dump(dict(package=pkg, sources=srcs, logical=s['logical'] + [['xc', 'XcA']], order=['xc/XcList.v'] + s['order'], xc=['XC_%s.v' % pkg]),
              open(os.path.join(d, 'BUILD.json'), 'w'), indent=1)
print('ok')
