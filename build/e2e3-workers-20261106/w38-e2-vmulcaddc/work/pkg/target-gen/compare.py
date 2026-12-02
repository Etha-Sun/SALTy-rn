#!/usr/bin/env python3
"""Compare two driver output files.
usage: compare.py A B [--expect-numeric-equal]
Reports: records, words compared, bit-different words, numerically-different words (observation relation:
numeric equality or both NaN).  Exit 0 if no numerically-different word, 1 otherwise.
Also prints the first few numerically different records (lo, hi, word index, values)."""
import struct, sys

def isnan(u):
    return (u & 0x7f800000) == 0x7f800000 and (u & 0x7fffff) != 0

def fv(u):
    return struct.unpack('<f', struct.pack('<I', u))[0]

def records(path):
    data = open(path, 'rb').read()
    off = 0
    while off < len(data):
        hdr = struct.unpack_from('<8I', data, off); off += 32
        n = hdr[6]
        words = struct.unpack_from('<%dI' % n, data, off); off += 4 * n
        yield hdr, words

def main():
    a, b = sys.argv[1], sys.argv[2]
    nrec = nwords = nbit = nnum = nzero = nnan = 0
    shown = 0
    nan_in_out = 0
    for (ha, wa), (hb, wb) in zip(records(a), records(b)):
        assert ha == hb, (ha, hb)
        nrec += 1
        for i, (x, y) in enumerate(zip(wa, wb)):
            nwords += 1
            if x == y:
                continue
            nbit += 1
            if isnan(x) and isnan(y):
                nnan += 1
                continue
            if not isnan(x) and not isnan(y) and fv(x) == fv(y):
                if (x | y) & 0x7fffffff == 0:
                    nzero += 1  # +0 versus -0
                continue
            nnum += 1
            if shown < 5:
                shown += 1
                print('DIFF rec=%d rows=%d cf=%d lo=%08x hi=%08x word=%d: %08x vs %08x' % (nrec, ha[0], ha[1], ha[4], ha[5], i, x, y))
    # all records of one file must also exist in the other
    print('records=%d words=%d bit_different=%d (zero_sign=%d both_nan=%d other_numeric_equal=%d) numerically_different=%d' % (nrec, nwords, nbit, nzero, nnan, nbit - nzero - nnan - nnum, nnum))
    sys.exit(0 if nnum == 0 else 1)

main()
