"""Deterministic input data only. Original SIMD functions execute in harness.c.

Packing follows XNNPACK@867d5a34 src/reference/packing.cc:4695-4741.
This is test-data construction, not an intrinsic or kernel implementation.
"""
import random
import struct


def bits(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


def pack(kernel, bias, channels):
    out = []
    for start in range(0, channels, 4):
        n = min(channels - start, 4)
        out.extend(bias[start + min(lane, n - 1)] for lane in range(4))
        for dx in range(3):
            for ci in range(3):
                for ky in range(3):
                    out.extend(kernel[(((start + min(lane, n - 1)) * 3 + ky) * 3 + dx) * 3 + ci]
                               for lane in range(4))
    return out


def case(name, h=5, w=5, channels=4, start=0, end=None, top=1, gaps=False):
    oh, ow = (h + 1) // 2, (w + 1) // 2
    hs = ow + (2 if gaps else 0)
    return dict(id=name, H=h, W=w, Start=start, End=oh if end is None else end,
                Top=top, C=channels, Hs=hs, Cs=hs * oh + (3 if gaps else 0),
                lo=bits(-33554432.0), hi=bits(33554432.0),
                image=[bits(1.0)] * (3 * h * w), zero=[0] * (3 * w),
                kernel=[0] * (channels * 27), bias=[0] * channels)


def finish(c):
    c['weights'] = pack(c['kernel'], c['bias'], c['C'])
    return c


def counterexamples():
    out = []
    c = case('finite_reorder')
    c['bias'] = [bits(16777216.0)] * 4
    for oc in range(4):
        c['kernel'][((oc * 3 + 1) * 3 + 0) * 3 + 0] = bits(1.0)
        c['kernel'][((oc * 3 + 0) * 3 + 0) * 3 + 1] = bits(-16777216.0)
    c['observe'] = dict(c=0, y=1, x=1)
    out.append(finish(c))
    c = case('nan_bias', h=3, w=3)
    c['bias'] = [0x7fc00000] * 4
    c['lo'], c['hi'] = bits(-2.0), bits(2.0)
    c['observe'] = dict(c=0, y=0, x=0)
    out.append(finish(c))
    c = case('missing_right_inf', h=5, w=5)
    c['lo'], c['hi'] = bits(-2.0), bits(2.0)
    for oc in range(4):
        c['kernel'][((oc * 3 + 0) * 3 + 2) * 3 + 0] = 0x7f800000
    c['observe'] = dict(c=0, y=1, x=2)
    out.append(finish(c))
    c = case('integer_control', h=5, w=33, channels=5, gaps=True)
    c['bias'] = [bits(i - 2) for i in range(5)]
    c['kernel'] = [bits((i * 5 + 1) % 7 - 3) for i in range(135)]
    c['image'] = [bits((i * 3 + 2) % 7 - 3) for i in range(len(c['image']))]
    c['observe'] = dict(c=4, y=2, x=16)
    out.append(finish(c))
    return out


def sweep():
    rng = random.Random(2026111104)
    out = []
    widths = [1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33]
    for iw, w in enumerate(widths):
        for ci, channels in enumerate([1, 2, 3, 4, 5, 8]):
            h = [1, 3, 5, 6, 9][(iw + ci) % 5]
            c = case('integer_w%d_c%d' % (w, channels), h=h, w=w, channels=channels, gaps=bool(ci % 2))
            if h >= 5 and ci % 3 == 0:
                c['Start'] = 2
            c['class'] = 'integer'
            c['image'] = [bits(rng.randrange(-3, 4)) for _ in c['image']]
            c['kernel'] = [bits(rng.randrange(-2, 3)) for _ in c['kernel']]
            c['bias'] = [bits(rng.randrange(-3, 4)) for _ in c['bias']]
            c['lo'], c['hi'] = bits(-100), bits(100)
            out.append(finish(c))
    for i in range(40):
        c = case('rounding_%d' % i, h=5 + i % 5, w=widths[i % len(widths)],
                 channels=[1, 3, 4, 5, 8][i % 5], gaps=bool(i % 2))
        c['class'] = 'finite_rounding'
        def finite():
            return bits(rng.choice([-1, 1]) * rng.uniform(0.5, 1.0) * 2 ** rng.randrange(-10, 21))
        c['image'] = [finite() for _ in c['image']]
        c['kernel'] = [finite() for _ in c['kernel']]
        c['bias'] = [finite() for _ in c['bias']]
        c['lo'], c['hi'] = bits(-2**60), bits(2**60)
        out.append(finish(c))
    return out


def encode(cases):
    lines = []
    for c in cases:
        header = ' '.join(str(c[k]) for k in ['H', 'W', 'Start', 'End', 'Top', 'C', 'Hs', 'Cs'])
        data = [c['lo'], c['hi'], *c['image'], *c['zero'], *c['weights']]
        lines.append(header + ' ' + ' '.join('%08x' % b for b in data))
    return '\n'.join(lines) + '\n'


def index(c, coord):
    return coord['c'] * c['Cs'] + coord['y'] * c['Hs'] + coord['x']
