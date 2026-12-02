#!/usr/bin/env python3
"""Differential test of the named lane functions of AvxModel.v against the real x86 intrinsics (evidence, not proof).
usage: run.py <outdir> <AvxModel.v dir> [ns=dir ...]   (Coq namespaces needed to import AvxModel; run under env-exec.sh)
Cases are generated deterministically (fixed seed); the Coq model evaluates them with Compute, hw.c with gcc intrinsics;
results are compared per function; exit 0 iff all identical. Writes <outdir>/result.json."""
import json, os, random, re, subprocess, sys

T = os.path.dirname(os.path.abspath(__file__))
out = os.path.abspath(sys.argv[1]); os.makedirs(out, exist_ok=True)
nsmap = sys.argv[2:]
rnd = random.Random(20261107)
BYTES = [0, 1, 2, 0x7e, 0x7f, 0x80, 0x81, 0xfe, 0xff]
WORDS = [0, 1, 0x7f, 0x80, 0xff, 0x7f7f7f7f, 0x80808080, 0xffffffff, 0x80000000, 0x7fffffff, 0x01010101, 0xfefefefe]


def word():
    k = rnd.randrange(4)
    if k == 0:
        return rnd.choice(WORDS)
    if k == 1:
        return sum(rnd.choice(BYTES) << (8 * i) for i in range(4))
    return rnd.getrandbits(32)


def words(n):
    return [word() for _ in range(n)]


def byte():
    return rnd.choice(BYTES) if rnd.randrange(2) else rnd.randrange(-128, 256)


N = 4000
cases = {}
cases['set1_epi8'] = [[v] for v in range(-128, 256)] + [[byte()] for _ in range(N)]
for nm, nb in (('loadu_i256', 32), ('loadu_i128', 16)):
    cases[nm] = [[rnd.randrange(0, 33)] + [byte() for _ in range(64)] for _ in range(N)]
for op in ('max_epi8', 'min_epi8', 'max_epu8', 'min_epu8'):
    cases[op + '_256'] = [words(16) for _ in range(N)]
    cases[op + '_128'] = [words(8) for _ in range(N)]
cases['cast256_128'] = [words(8) for _ in range(N)]
for nm in ('store_bytes_s', 'store_bytes_u'):
    cases[nm] = [[n] + words(8) for n in range(33) for _ in range(120)]
# unaligned_store_u32 / u16: value, byte offset (0..8) of the store inside the sentinel-filled buffer
for w, bits in ((32, 32), (16, 16)):
    for sg in ('s', 'u'):
        vals = [x & ((1 << bits) - 1) for x in WORDS] + [word() & ((1 << bits) - 1) for _ in range(300)]
        cases['unaligned_store_u%d_%s' % (w, sg)] = [[v, off] for off in range(9) for v in vals]
cases['unpackhi_epi64'] = [words(8) for _ in range(N)]
cases['srli_epi64'] = [[n] + words(4) for n in range(66) for _ in range(60)]
cases['srli_epi32'] = [[n] + words(4) for n in range(34) for _ in range(60)]
cases['cvtsi128_si32'] = [words(4) for _ in range(N)]

# Coq expression of the model function applied to the flat case list c
Z = lambda i: 'Znth %d c 0' % i
def sub(a, b):
    return 'firstn (Z.to_nat %d) (skipn (Z.to_nat %d) c)' % (b - a, a)
MODEL = {
    'set1_epi8': 'avx_set1_epi8 (%s)' % Z(0),
    'loadu_i256': 'avx_loadu_i256 (skipn 1 c) (%s)' % Z(0),
    'loadu_i128': 'avx_loadu_i128 (skipn 1 c) (%s)' % Z(0),
    'cast256_128': 'avx_cast256_128 c',
    'store_bytes_s': 'avx_store_bytes_s (skipn 1 c) (%s)' % Z(0),
    'store_bytes_u': 'avx_store_bytes_u (skipn 1 c) (%s)' % Z(0),
    'unaligned_store_u32_s': 'le_bytes_s (%s) 4' % Z(0),
    'unaligned_store_u32_u': 'le_bytes_u (%s) 4' % Z(0),
    'unaligned_store_u16_s': 'le_bytes_s (%s) 2' % Z(0),
    'unaligned_store_u16_u': 'le_bytes_u (%s) 2' % Z(0),
    'unpackhi_epi64': 'avx_unpackhi_epi64 (%s) (%s)' % (sub(0, 4), sub(4, 8)),
    'srli_epi64': 'avx_srli_epi64 (skipn 1 c) (%s)' % Z(0),
    'srli_epi32': 'avx_srli_epi32 (skipn 1 c) (%s)' % Z(0),
    'cvtsi128_si32': '[avx_cvtsi128_si32 c]',
}
for op in ('max_epi8', 'min_epi8', 'max_epu8', 'min_epu8'):
    MODEL[op + '_256'] = 'avx_%s (%s) (%s)' % (op, sub(0, 8), sub(8, 16))
    MODEL[op + '_128'] = 'avx_%s (%s) (%s)' % (op, sub(0, 4), sub(4, 8))
assert set(MODEL) == set(cases), set(MODEL) ^ set(cases)
FNS = list(cases)

v = ['From Coq Require Import ZArith List String.', 'Import ListNotations.', 'Open Scope Z_scope.',
     'Require Import VclampSpec.VclampSpec.', 'Require Import VclampAvx.AvxModel.',
     'Set Printing Width 1000000.', 'Set Printing Depth 1000000000.', '']
for f in FNS:
    v.append('Definition cases_%s : list (list Z) := [%s].' % (f, '; '.join('[%s]' % '; '.join(map(str, c)) for c in cases[f])))
    v.append('Definition run_%s := map (fun c : list Z => %s) cases_%s.' % (f, MODEL[f], f))
    v.append('Compute "@@%s"%%string.' % f)
    v.append('Compute run_%s.' % f)
open(out + '/Defs.v', 'w').write('\n'.join(v) + '\n')

import json as _j
cfg = _j.load(open(os.environ['QCP_COQ_FLAGS']))
flags = cfg['flags'][2:]
for p in nsmap:
    ns, d = p.split('=')
    flags += ['-R', d, ns]
r = subprocess.run(['bash', '-c', 'ulimit -s unlimited; exec coqc "$@"', 'x'] + flags + [out + '/Defs.v'], cwd=cfg['cwd'], capture_output=True, text=True)
open(out + '/coq_out.txt', 'w').write(r.stdout)
if r.returncode != 0:
    sys.stderr.write(r.stderr[-3000:]); sys.exit(3)

model = {}
cur = None
for line in r.stdout.splitlines():
    m = re.match(r'\s*=\s*"@@(\w+)"', line)
    if m:
        cur = m.group(1); continue
    if cur and line.strip().startswith('='):
        rows = re.findall(r'\[([^\[\]]*)\]', line.strip()[1:].strip()[1:-1] if False else line)
        rows = [re.findall(r'-?\d+', x) for x in rows]
        # the outermost "[...]" holds the rows; findall on inner brackets returns each row
        model[cur] = rows
        cur = None
for f in FNS:
    assert f in model and len(model[f]) == len(cases[f]), (f, len(model.get(f, [])))

with open(out + '/cases.txt', 'w') as fh:
    for f in FNS:
        for c in cases[f]:
            fh.write('%s %d %s\n' % (f, len(c), ' '.join(map(str, c))))
REPO = os.environ.get('VEKTO_REPO', '/srv/home/yuechunsun/tools/lean')
UH = os.path.abspath(os.path.join(T, '../../../impl/unaligned.h'))
XH = os.path.join(REPO, 'benchmark/XNNPACK/src/xnnpack/unaligned.h')
assert open(UH, 'rb').read() == open(XH, 'rb').read(), 'package impl/unaligned.h differs from the pinned XNNPACK header'
subprocess.run(['gcc', '-O1', '-mavx2', '-msse4.1', '-Wall', '-Werror', '-I', os.path.join(REPO, 'benchmark/XNNPACK'), '-DUNALIGNED_H="%s"' % UH,
                '-o', out + '/hw', T + '/hw.c'], check=True)
assert 'avx2' in open('/proc/cpuinfo').read()
hw = subprocess.run([out + '/hw'], stdin=open(out + '/cases.txt'), capture_output=True, text=True)
assert hw.returncode == 0, hw.returncode
open(out + '/hw.txt', 'w').write(hw.stdout)
hwrows = {f: [] for f in FNS}
for line in hw.stdout.splitlines():
    t = line.split()
    hwrows[t[0]].append(t[1:])

res = {}
ok = True
for f in FNS:
    mm = sum(1 for a, b in zip(model[f], hwrows[f]) if a != b) + abs(len(model[f]) - len(hwrows[f]))
    res[f] = {'cases': len(cases[f]), 'mismatches': mm}
    ok &= mm == 0
gcc = subprocess.run(['gcc', '--version'], capture_output=True, text=True).stdout.splitlines()[0]
json.dump({'ok': ok, 'gcc': gcc, 'flags': '-O1 -mavx2 -msse4.1', 'unaligned_h_sha256': __import__('hashlib').sha256(open(UH, 'rb').read()).hexdigest(), 'functions': res, 'total_cases': sum(x['cases'] for x in res.values())},
          open(out + '/result.json', 'w'), indent=1)
for f in FNS:
    print('%-16s %6d cases  %s' % (f, res[f]['cases'], 'OK' if res[f]['mismatches'] == 0 else 'MISMATCH %d' % res[f]['mismatches']))
sys.exit(0 if ok else 1)
