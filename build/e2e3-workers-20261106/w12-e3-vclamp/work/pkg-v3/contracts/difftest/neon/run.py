#!/usr/bin/env python3
"""Differential test of the named lane functions of NeonModel.v against the real AArch64 NEON intrinsics (evidence, not proof).
usage: run.py <outdir> <zig dir> [ns=dir ...]   (Coq namespaces needed to import NeonModel; run under env-exec.sh)
The Coq model evaluates fixed-seed cases with Compute; hw.c is cross-compiled with zig cc (clang) and run under qemu-aarch64-static;
results are compared per function; exit 0 iff all identical. Writes <outdir>/result.json."""
import json, os, random, re, subprocess, sys

T = os.path.dirname(os.path.abspath(__file__))
out = os.path.abspath(sys.argv[1]); os.makedirs(out, exist_ok=True)
tools = os.path.abspath(sys.argv[2])
nsmap = sys.argv[3:]
rnd = random.Random(20261107)
BYTES = [0, 1, 2, 0x7e, 0x7f, 0x80, 0x81, 0xfe, 0xff]


def byte():
    return rnd.choice(BYTES) if rnd.randrange(2) else rnd.randrange(0, 256)


def word():
    k = rnd.randrange(3)
    if k == 0:
        return sum(rnd.choice(BYTES) << (8 * i) for i in range(8))
    return rnd.getrandbits(64)


def sbyte():
    return rnd.choice([-128, -127, -1, 0, 1, 126, 127]) if rnd.randrange(2) else rnd.randrange(-128, 128)


N = 4000
cases = {}
for f in ('vmax_s8', 'vmin_s8', 'vmax_u8', 'vmin_u8'):
    cases[f] = [[word(), word()] for _ in range(N)]
for f in ('vext_s8', 'vext_u8'):
    cases[f] = [[k, word(), word()] for k in range(8) for _ in range(500)]
for f in ('vld1_s8', 'vld1_u8'):
    cases[f] = [[byte() if f.endswith('u8') else sbyte() for _ in range(8)] for _ in range(N)]
for f in ('vget_low_s8', 'vget_low_u8'):
    cases[f] = [[byte() if f.endswith('u8') else sbyte() for _ in range(16)] for _ in range(N)]
for f in ('vst1_s8', 'vst1_u8', 'vst1_lane_u32_s', 'vst1_lane_u32_u', 'vst1_lane_u16_s', 'vst1_lane_u16_u', 'vst1_lane_s8', 'vst1_lane_u8'):
    cases[f] = [[word()] for _ in range(N)]
for f in ('vmaxq_s8', 'vminq_s8'):
    cases[f] = [[sbyte() for _ in range(32)] for _ in range(N)]
for f in ('vmaxq_u8', 'vminq_u8'):
    cases[f] = [[byte() for _ in range(32)] for _ in range(N)]

for f in ('vdupq_n_s8', 'vdupq_n_u8'):
    cases[f] = [[byte() if f.endswith('u8') else sbyte()] for _ in range(N)]
for f in ('vld1q_vst1q_s8', 'vld1q_vst1q_u8'):
    cases[f] = [[byte() if f.endswith('u8') else sbyte() for _ in range(16)] for _ in range(N)]

Z = lambda i: 'Znth %d c 0' % i
L = lambda m, k: '(%s (%s) %d)' % (m, Z(0), k)
def pack(f):
    return 'pack8 ' + ' '.join(f(k) for k in range(8))
def lanes(m, w, k):
    return '(%s (%s) %d)' % (m, w, k)
def bin64(op, lm):
    return pack(lambda k: '(%s %s %s)' % (op, lanes(lm, Z(0), k), lanes(lm, Z(1), k)))
def q(op):
    return 'map (fun p : Z * Z => %s (fst p) (snd p)) (combine (firstn 16 c) (skipn 16 c))' % op
MODEL = {
    'vmax_s8': bin64('s8_max', 'lane8s'), 'vmin_s8': bin64('s8_min', 'lane8s'),
    'vmax_u8': bin64('u8_max', 'lane8u'), 'vmin_u8': bin64('u8_min', 'lane8u'),
    'vext_s8': 'ext8 (%s) (%s) (%s)' % (Z(1), Z(2), Z(0)), 'vext_u8': 'ext8 (%s) (%s) (%s)' % (Z(1), Z(2), Z(0)),
    'vld1_s8': 'pack8 ' + ' '.join('(%s)' % Z(k) for k in range(8)), 'vld1_u8': 'pack8 ' + ' '.join('(%s)' % Z(k) for k in range(8)),
    'vget_low_s8': 'pack8 ' + ' '.join('(%s)' % Z(k) for k in range(8)), 'vget_low_u8': 'pack8 ' + ' '.join('(%s)' % Z(k) for k in range(8)),
    'vst1_s8': 'vlist8 ' + ' '.join(lanes('lane8s', Z(0), k) for k in range(8)),
    'vst1_u8': 'vlist8 ' + ' '.join(lanes('lane8u', Z(0), k) for k in range(8)),
    'vst1_lane_u32_s': 'vlist4 ' + ' '.join(lanes('lane8s', Z(0), k) for k in range(4)),
    'vst1_lane_u32_u': 'vlist4 ' + ' '.join(lanes('lane8u', Z(0), k) for k in range(4)),
    'vst1_lane_u16_s': 'vlist2 ' + ' '.join(lanes('lane8s', Z(0), k) for k in range(2)),
    'vst1_lane_u16_u': 'vlist2 ' + ' '.join(lanes('lane8u', Z(0), k) for k in range(2)),
    'vst1_lane_s8': 'vlist1 ' + lanes('lane8s', Z(0), 0),
    'vst1_lane_u8': 'vlist1 ' + lanes('lane8u', Z(0), 0),
    'vdupq_n_s8': 'repeat (%s) 16' % Z(0), 'vdupq_n_u8': 'repeat (%s) 16' % Z(0),
    'vld1q_vst1q_s8': 'vlist16 ' + ' '.join('(%s)' % Z(k) for k in range(16)),
    'vld1q_vst1q_u8': 'vlist16 ' + ' '.join('(%s)' % Z(k) for k in range(16)),
    'vmaxq_s8': q('s8_max'), 'vminq_s8': q('s8_min'), 'vmaxq_u8': q('u8_max'), 'vminq_u8': q('u8_min'),
}
assert set(MODEL) == set(cases), set(MODEL) ^ set(cases)
FNS = list(cases)
SCALAR = {f for f in FNS if f in ('vmax_s8', 'vmin_s8', 'vmax_u8', 'vmin_u8', 'vext_s8', 'vext_u8', 'vld1_s8', 'vld1_u8', 'vget_low_s8', 'vget_low_u8')}

v = ['From Coq Require Import ZArith List String.', 'Import ListNotations.', 'Open Scope Z_scope.',
     'Require Import VclampSpec.VclampSpec.', 'Require Import VclampNeon.NeonModel.',
     'Set Printing Width 1000000.', 'Set Printing Depth 1000000000.', '']
for f in FNS:
    v.append('Definition cases_%s : list (list Z) := [%s].' % (f, '; '.join('[%s]' % '; '.join(map(str, c)) for c in cases[f])))
    body = MODEL[f] if f not in SCALAR else '[%s]' % MODEL[f]
    v.append('Definition run_%s := map (fun c : list Z => %s) cases_%s.' % (f, body, f))
    v.append('Compute "@@%s"%%string.' % f)
    v.append('Compute run_%s.' % f)
open(out + '/Defs.v', 'w').write('\n'.join(v) + '\n')

cfg = json.load(open(os.environ['QCP_COQ_FLAGS']))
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
        rows = re.findall(r'\[([^\[\]]*)\]', line)
        model[cur] = [re.findall(r'-?\d+', x) for x in rows]
        cur = None
for f in FNS:
    assert f in model and len(model[f]) == len(cases[f]), (f, len(model.get(f, [])))

with open(out + '/cases.txt', 'w') as fh:
    for f in FNS:
        for c in cases[f]:
            fh.write('%s %d %s\n' % (f, len(c), ' '.join(map(str, c))))
zig = tools + '/ziglang/zig'
qemu = tools + '/qemu-aarch64-static'
subprocess.run([zig, 'cc', '-target', 'aarch64-linux-musl', '-O1', '-static', '-o', out + '/hw', T + '/hw.c'], check=True)
hw = subprocess.run([qemu, out + '/hw'], stdin=open(out + '/cases.txt'), capture_output=True, text=True)
assert hw.returncode == 0, (hw.returncode, hw.stderr[-500:])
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
ver = subprocess.run([zig, 'cc', '--version'], capture_output=True, text=True).stdout.splitlines()[0]
json.dump({'ok': ok, 'compiler': ver, 'flags': '-target aarch64-linux-musl -O1 -static', 'emulator': 'qemu-aarch64-static',
           'functions': res, 'total_cases': sum(x['cases'] for x in res.values())}, open(out + '/result.json', 'w'), indent=1)
for f in FNS:
    print('%-16s %6d cases  %s' % (f, res[f]['cases'], 'OK' if res[f]['mismatches'] == 0 else 'MISMATCH %d' % res[f]['mismatches']))
sys.exit(0 if ok else 1)
