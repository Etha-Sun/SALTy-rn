#!/usr/bin/env python3
"""Create the verbatim copies + BUILD.json of the cross-check directories W09, W10, W06rvv (worker C)."""
import hashlib, json, os, shutil
HERE = os.path.dirname(os.path.abspath(__file__))
B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
W10 = 'w10-e2-f32vsigmoid/work/f32-vsigmoid-v3/proof/bridge/Lanes/'
SPEC = {
    'W09': dict(base='w09-e2-f32velu/work/',
                files=[('contracts/rvv/Lanes.v', 'pkg/Lanes.v')],
                logical=[['pkg', 'VektoRvvW09'], ['xch', 'XCC']], order=['xch/XCHelp.v', 'pkg/Lanes.v'],
                xc=['XC_W09.v']),
    'W10': dict(base='',
                files=[(W10 + 'LaneBase.v', 'pkg/LaneBase.v'), (W10 + 'AvxLanes.v', 'pkg/AvxLanes.v'),
                       (W10 + 'RvvLanes.v', 'pkg/RvvLanes.v'), (W10 + 'RvvLists.v', 'pkg/RvvLists.v'),
                       (W10 + 'SigmoidLanes.v', 'pkg/SigmoidLanes.v'), (W10 + 'Vsetvl.v', 'pkg/Vsetvl.v')],
                logical=[['pkg', 'SigLanes'], ['xch', 'XCC']],
                order=['xch/XCHelp.v', 'pkg/LaneBase.v', 'pkg/AvxLanes.v', 'pkg/RvvLanes.v', 'pkg/RvvLists.v',
                       'pkg/SigmoidLanes.v', 'pkg/Vsetvl.v'],
                xc=['XC_W10.v', 'XC_W10_sigmoid.v']),
    'W06rvv': dict(base='w06-e2-x8lut/work/pkg-v3/',
                   files=[('proof/bridge/LutSpec.v', 'pkg/LutSpec.v')],
                   logical=[['pkg', 'LutSpec'], ['xch', 'XCC']], order=['xch/XCHelp.v', 'pkg/LutSpec.v'],
                   xc=['XC_W06rvv.v']),
}
for pkg, s in SPEC.items():
    d = os.path.join(HERE, pkg)
    srcs = []
    for orig, cp in s['files']:
        os.makedirs(os.path.dirname(os.path.join(d, cp)), exist_ok=True)
        shutil.copyfile(B + s['base'] + orig, os.path.join(d, cp))
        srcs.append(dict(copy=cp, original=s['base'] + orig,
                         sha256=hashlib.sha256(open(os.path.join(d, cp), 'rb').read()).hexdigest()))
    os.makedirs(os.path.join(d, 'xch'), exist_ok=True)
    shutil.copyfile(os.path.join(HERE, 'XCHelp_C.v'), os.path.join(d, 'xch/XCHelp.v'))
    json.dump(dict(package=pkg, sources=srcs, logical=s['logical'], order=s['order'], xc=s['xc']),
              open(os.path.join(d, 'BUILD.json'), 'w'), indent=1)
print('ok')
