"""Deterministic original-body inputs, not a semantic replacement of either kernel."""
import random
import struct


def hx(v):
    return '%08x' % v


def fbits(v):
    return struct.unpack('<I', struct.pack('<f', v))[0]


def make_case(name, kind, k=2, c=1, pixels=1, values=None, lo=0xff800000,
              hi=0x7f800000, offset=0, stride=0, gap=0, alias=-1, aliasoff=0,
              table_step=None, seed=5):
    taps = max(k, 1)
    step = taps if table_step is None else table_step
    nr = taps + (pixels - 1) * step
    nw = max((offset + (pixels - 1) * stride) // 4 + ((c + 3) // 4) * 4 + 4,
             aliasoff + (pixels - 1) * (c + gap) + c + 4)
    rng = random.Random(seed)
    # Guard/padding values vary by row, channel and pixel offset too.
    rows = [[fbits(rng.randrange(-1024, 1025) / 16.0) for j in range(nw)] for r in range(nr)]
    if values is not None:
        assert len(values) == nr
        for r, v in enumerate(values):
            if isinstance(v, int):
                for j in range(c):
                    rows[r][offset // 4 + j] = v
            else:
                assert len(v) == c
                rows[r][offset // 4:offset // 4 + c] = v
    return dict(id=name, kind=kind, pixels=pixels, kernel_elements=k, channels=c,
                row_words=nw, rows=[[hx(x) for x in row] for row in rows],
                table=list(range(nr)), input_offset_bytes=offset,
                input_pixel_stride_bytes=stride, input_increment_bytes=step * 8,
                output_increment_bytes=(c + gap) * 4, alias_row=alias,
                alias_offset_words=aliasoff, min=hx(lo), max=hx(hi))


def cases():
    qnan, snan, one, zero = 0x7fc12345, 0x7f812345, 0x3f800000, 0
    out = [
        make_case('nan_first', 'nan_data', values=[qnan, one]),
        make_case('nan_second', 'nan_data', values=[one, qnan]),
        make_case('snan_first', 'nan_data', values=[snan, one]),
        make_case('nan_tree9', 'nan_data', k=9,
                  values=[0x7fc11111, zero, 0x7fc22222] + [zero] * 6),
        make_case('nan_all', 'nan_data', values=[qnan, qnan]),
        make_case('nan_late_pass', 'nan_data', k=10, values=[zero] * 9 + [qnan]),
        make_case('nan_lower_bound', 'nan_bounds', k=1, values=[one], lo=qnan),
        make_case('nan_upper_bound', 'nan_bounds', k=1, values=[one], hi=qnan),
        make_case('nan_both_bounds', 'nan_bounds', k=1, values=[one], lo=qnan, hi=0xffc54321),
        make_case('alias_late_tap', 'alias_diagnostic', k=10,
                  values=[one] * 9 + [0x42c80000], alias=9),
        make_case('alias_shift_channel', 'alias_diagnostic', k=1, c=5,
                  values=[[fbits(float(i)) for i in range(1, 6)]], alias=0, aliasoff=1),
        make_case('zero_kernel_extension', 'unreachable_k0', k=0, values=[one]),
        make_case('reversed_bounds_extension', 'unreachable_bounds', k=10,
                  values=[one] * 10, lo=fbits(2.0), hi=fbits(-2.0)),
    ]
    # Channel tails and both sides of every e32m8 VLMAX (32,64,128).
    ks = [1, 2, 5, 8, 9, 10, 17, 18, 25]
    cs = [1, 2, 3, 4, 5, 31, 32, 33, 63, 64, 65, 127, 128, 129]
    for ki, k in enumerate(ks):
        for ci, c in enumerate(cs):
            out.append(make_case('finite_k%d_c%d' % (k, c), 'finite_control', k=k, c=c,
                pixels=1 + (ki + ci) % 3, offset=(ci % 3) * 4,
                stride=(ki % 2) * 4, gap=ci % 4,
                lo=fbits(-3.0), hi=fbits(3.0), seed=100 + ki * 100 + ci))
    for c in cs:
        out.append(make_case('nan_tail_c%d' % c, 'nan_data', k=2, c=c,
                            values=[[one] * (c - 1) + [qnan], [one] * c]))
    special = [0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x807fffff,
               0x00800000, 0x80800000, 0x7f7fffff, 0xff7fffff,
               0x7f800000, 0xff800000]
    for i, x in enumerate(special):
        out.append(make_case('special_%02d' % i, 'ordered_special_control',
                            values=[x, special[-i - 1]]))
    out.append(make_case('mixed_signed_zero', 'ordered_special_control', k=10, c=3,
                        values=[[0, 0x80000000, 0x80000000], [0x80000000, 0, 0x80000000]] * 5))
    # Overlapping input windows are normal: stride width 1, pooling 1x10.
    out.append(make_case('overlapping_windows', 'finite_control', k=10, c=33,
                        pixels=3, table_step=1, offset=4, gap=2))
    return out


def protocol(cases_):
    lines = []
    for d in cases_:
        lines.append(' '.join(map(str, [d['id'], d['pixels'], d['kernel_elements'],
            d['channels'], len(d['rows']), d['row_words'], len(d['table']),
            d['input_offset_bytes'], d['input_pixel_stride_bytes'],
            d['input_increment_bytes'], d['output_increment_bytes'],
            d['alias_row'], d['alias_offset_words'], d['min'], d['max']])))
        lines.append(' '.join(map(str, d['table'])))
        lines.extend(' '.join(row) for row in d['rows'])
    return '\n'.join(lines) + '\n'


def ordered_max(a, b):
    if (a & 0x7fffffff) == 0 and (b & 0x7fffffff) == 0:
        return a & b
    key = lambda x: x ^ (0xffffffff if x & 0x80000000 else 0x80000000)
    return a if key(a) > key(b) else b


def ordered_min(a, b):
    if (a & 0x7fffffff) == 0 and (b & 0x7fffffff) == 0:
        return a | b
    key = lambda x: x ^ (0xffffffff if x & 0x80000000 else 0x80000000)
    return a if key(a) < key(b) else b


def control_oracle(d):
    """Independent ordered-value max-and-clamp oracle, only for no-NaN controls."""
    assert d['kind'] in ('finite_control', 'ordered_special_control')
    result = []
    for p in range(d['pixels']):
        start = p * d['input_increment_bytes'] // 8
        for j in range(d['channels']):
            idx = (d['input_offset_bytes'] + p * d['input_pixel_stride_bytes']) // 4 + j
            xs = [int(d['rows'][d['table'][start + t]][idx], 16)
                  for t in range(d['kernel_elements'])]
            assert all((v & 0x7fffffff) <= 0x7f800000 for v in xs)
            acc = xs[0]
            for x in xs[1:]:
                acc = ordered_max(acc, x)
            result.append(hx(ordered_min(ordered_max(acc, int(d['min'], 16)), int(d['max'], 16))))
    return result
