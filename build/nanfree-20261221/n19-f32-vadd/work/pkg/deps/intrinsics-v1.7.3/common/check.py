#!/usr/bin/env python3
"""Common v1.6.7 gate. All observations and Coq files are regenerated.
python3 lib/common/check.py --jobs 32 --run-dir <empty> [--repo-root <repo>]
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--jobs', type=int, required=True)
ap.add_argument('--run-dir', type=Path, required=True)
ap.add_argument('--repo-root', type=Path)
a = ap.parse_args()
if a.jobs != 32:
    ap.error('configured worker count must be 32')
repo = a.repo_root
if repo is None:
    repo = next((p for p in HERE.parents if (p/'.local/qcp/runtime/coq-flags.json').is_file()), None)
if repo is None:
    ap.error('pass --repo-root for an independently relocated library')
repo = repo.resolve()
run = a.run_dir.resolve()
if run.exists() and any(run.iterdir()):
    ap.error('--run-dir must be empty')
run.mkdir(parents=True, exist_ok=True)
logs = run/'logs'
logs.mkdir()
state = {'argv': [sys.executable]+sys.argv, 'jobs': a.jobs, 'start': time.time(), 'gates': {}, 'commands': [],
         'scope': 'common v1.6.7: signed/unsigned floor providers, v1.6.4 floor and helper regression', 'rc': 1}

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def record():
    (run/'status.json').write_text(json.dumps(state, indent=2)+'\n')

def gate(name, ok, detail=None):
    state['gates'][name] = {'ok': bool(ok), 'detail': detail}
    record()
    print(('PASS ' if ok else 'FAIL ')+name, flush=True)
    if not ok:
        raise RuntimeError(name)

def call(cmd, name, *, input=None, cwd=None):
    cmd = [str(s) for s in cmd]
    state['commands'].append({'argv': cmd, 'timeout_s': 300, 'log': str(logs/(name+'.log'))})
    p = subprocess.run(cmd, input=input, capture_output=True, text=True, timeout=300, cwd=cwd or run)
    (logs/(name+'.log')).write_text(p.stdout+p.stderr)
    return p

def norm(s):
    return ' '.join(s.split())

def floor_contract(s):
    m = re.search(r'double floor\(double x\)\s*/\*@.*?\*/;', s, re.S)
    return norm(m.group()) if m else None

def provider_contract(s):
    m = re.search(r'long long qcp_floor_i64\(long long x\)\s*/\*@.*?\*/;', s, re.S)
    return norm(m.group()) if m else None

def unsigned_provider_contract(s):
    m = re.search(r'unsigned long long qcp_floor_u64\(unsigned long long x\)\s*/\*@.*?\*/;', s, re.S)
    return norm(m.group()) if m else None

try:
    manifest = json.loads((HERE/'ledger-v165.json').read_text())
    for f, h in manifest['sources'].items():
        gate('pin source '+f, sha(HERE/f) == h)
    toolpaths = {}
    for name, v in manifest['tools'].items():
        p = Path(v['path']) if v.get('system') else repo/v['path']
        gate('pin tool '+name, sha(p) == v['sha256'])
        toolpaths[name] = p
    state['ledger_sha256'] = sha(HERE/'ledger-v165.json')
    env = toolpaths['env']
    flags = json.loads(toolpaths['coq_flags'].read_text())['flags']
    lib = run/'common'
    shutil.copytree(HERE, lib, ignore=shutil.ignore_patterns('__pycache__'))
    qs = ['-Q', lib, 'CommonLib']
    def coq(path, name):
        return call(['prlimit', '--as=17179869184', env]+flags+qs+[path], name)
    for f in ('CommonLib.v', 'FloorModel.v', 'FloorI64.v', 'FloorU64.v'):
        p = coq(lib/f, f)
        gate('compile '+f, p.returncode == 0)
    gate('original CommonLib model preserved', sha(lib/'CommonLib.v') == manifest['baseline_common_model_sha256'])
    for f in lib.glob('*.v'):
        txt = re.sub(r'\(\*.*?\*\)', '', f.read_text(), flags=re.S)
        gate('source hygiene '+f.name, not re.search(r'\b(Admitted|Axiom|Parameter|admit|addr_of_arrow_field_inv|timeout)\b', txt))
    expected = manifest['floor_contract']
    header = (lib/'common_contracts.h').read_text()
    gate('floor signature and contract exact', floor_contract(header) == expected)
    before_u64 = re.sub(r'/\* R53 unsigned provider;.*?qcp_floor_u64.*?\*/;\n', '', header, count=1, flags=re.S)
    gate('all earlier v165 declarations unchanged', hashlib.sha256(before_u64.encode()).hexdigest() == manifest['baseline_v165_i64_header_sha256'])
    gate('v165 FloorI64 unchanged', sha(lib/'FloorI64.v') == manifest['baseline_v165_i64_model_sha256'])
    stripped = re.sub(r'/\* R53 integer provider;.*?qcp_floor_i64.*?\*/;\n', '', before_u64, count=1, flags=re.S)
    gate('all v164 declarations unchanged', hashlib.sha256(stripped.encode()).hexdigest() == manifest['baseline_v164_header_sha256'])
    gate('v164 FloorModel unchanged', sha(lib/'FloorModel.v') == manifest['baseline_v164_model_sha256'])
    provider_expected = manifest['provider_contract']
    gate('provider signature and contract exact', provider_contract(header) == provider_expected)
    mutations = [header.replace('Ensure __return == x@pre', 'Ensure __return == x@pre + 1'),
                 header.replace('long long qcp_floor_i64(long long x)', 'int qcp_floor_i64(long long x)'),
                 header.replace('Require -9007199254740991 <= x', 'Require -66578 <= x')]
    gate('provider contract mutations rejected', all(provider_contract(s) != provider_expected for s in mutations))
    unsigned_expected = manifest['unsigned_provider_contract']
    gate('unsigned provider signature and contract exact', unsigned_provider_contract(header) == unsigned_expected)
    mutations = [header.replace('Ensure __return == x@pre', 'Ensure __return == x@pre + 1'),
                 header.replace('unsigned long long qcp_floor_u64(unsigned long long x)', 'long long qcp_floor_u64(unsigned long long x)'),
                 header.replace('Require x <= 9007199254740991', 'Require x <= 66578')]
    gate('unsigned provider contract mutations rejected', all(unsigned_provider_contract(s) != unsigned_expected for s in mutations))
    changes = [header.replace('Ensure __return == fp64_of_Z(n)', 'Ensure __return == fp64_of_Z(n+1)'),
               header.replace('double floor(double x)', 'float floor(double x)'),
               header.replace('Require -9007199254740991', 'Require -66578')]
    gate('contract mutations rejected', all(floor_contract(x) != expected for x in changes))
    for kind in ('CHAR', 'UCHAR'):
        src = run/(kind.lower()+'.c')
        src.write_text('#define VEKTO_COMMON_BYTES_'+kind+'\n'+(lib/'floor_i64_qcp.c').read_text())
        pp = run/(kind.lower()+'_pp.c')
        p = call([toolpaths['gcc'], '-E', '-P', '-CC', '-nostdinc', '-I', lib, src, '-o', pp], 'pp_'+kind)
        gate('preprocess '+kind, p.returncode == 0 and floor_contract(pp.read_text()) == expected
             and provider_contract(pp.read_text()) == provider_expected
             and unsigned_provider_contract(pp.read_text()) == unsigned_expected)
        strat = run/'strat'
        strat.mkdir(exist_ok=True)
        (strat/'empty.strategies').write_text('')
        out = run/('qcp_'+kind)
        p = call([env, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                  '--input-file='+str(pp), '--coq-output-dir='+str(out), '--coq-logic-path=Probe',
                  '-slp', strat, 'empty'], 'qcp_'+kind)
        gate('QCP header '+kind, p.returncode == 0)
        goals = list(out.glob('*_goal.v'))
        gate('QCP emitted goals '+kind, bool(goals))
        for g in goals:
            gate('unsigned call obligations present '+kind, 'provider_unsigned_batch_count' in g.read_text())
            p = coq(g, 'goal_'+kind)
            gate('compile QCP goal '+kind, p.returncode == 0)
    limit = 2**53-1
    rng = random.Random(20261112)
    nums = set(range(-256, 257))
    for power in range(54):
        for delta in range(-4, 5):
            for sign in (-1, 1):
                n = sign*((1 << power)+delta)
                if abs(n) <= limit:
                    nums.add(n)
    for edge in (66578, 66579, 2**24, 2**31, 2**32, limit):
        for d in range(-8, 9):
            if abs(edge+d) <= limit:
                nums.update((edge+d, -edge-d))
    nums.update(rng.randint(-limit, limit) for _ in range(2048))
    nums = sorted(nums)
    (run/'integers.txt').write_text(''.join(str(n)+'\n' for n in nums))
    state['integer_cases'] = len(nums)
    # Compile and execute the shared provider body itself, never a harness copy.
    body = re.sub(r'/\*.*?\*/|^#[^\n]*$', '', (lib/'floor_i64.c').read_text(), flags=re.S | re.M)
    gate('host provider body exact', norm(body) == 'long long qcp_floor_i64(long long x) { return (long long) floor((double) x); }')
    provider_data = []
    for opt in ('-O0', '-O2'):
        exe = run/('provider_'+opt[1:])
        cmd = [toolpaths['gcc'], opt, '-std=c11', '-fno-builtin', '-frounding-math', '-ffp-contract=off',
               lib/'floor_i64_probe.c', lib/'floor_i64.c', '-o', exe, '-lm', '-ldl']
        gate('build provider body '+opt, call(cmd, 'build_provider_'+opt[1:]).returncode == 0)
        p = call([exe, toolpaths['libm']], 'provider_'+opt[1:], input=(run/'integers.txt').read_text())
        gate('execute provider body '+opt, p.returncode == 0)
        rows = [tuple(map(int, row.split())) for row in p.stdout.splitlines()]
        gate('complete provider observations '+opt,
             len(rows) == len(nums)*4 and {(x,m) for x,m,y,z in rows} == {(x,m) for x in nums for m in range(4)})
        provider_data.extend((x,y,z) for x,m,y,z in rows)
    provider_unique = sorted(set(provider_data))
    state['provider_observations'] = len(provider_data)
    state['provider_unique_triples'] = len(provider_unique)
    provider_diffs = []
    for i in range(32):
        f = lib/('DiffProvider%02d.v' % i)
        rows = provider_unique[i::32]
        f.write_text('From Coq Require Import ZArith List Bool.\nFrom CommonLib Require Import FloorI64.\n'
            'Import ListNotations. Local Open Scope Z_scope.\n'
            'Definition rows : list (Z * Z * Z) := ['+';'.join('(%d,%d,%d)' % row for row in rows)+'].\n'
            'Lemma ok : forallb (fun row => let \'(x,y,z) := row in common_floor_i64_observationb x y z) rows = true.\n'
            'Proof. vm_compute. reflexivity. Qed.\n'
            'Lemma checked : Forall (fun row => let \'(x,y,z) := row in common_floor_i64_model x = y /\\ common_floor_i64_model x = z) rows.\n'
            'Proof. apply common_floor_i64_rows_sound. exact ok. Qed.\n')
        provider_diffs.append(f)
    with ThreadPoolExecutor(a.jobs) as ex:
        results = list(ex.map(lambda f: coq(f, f.stem), provider_diffs))
    gate('provider observations equal Coq conversion model', all(p.returncode == 0 for p in results))
    bad = lib/'ProviderNegative.v'
    bad.write_text('From Coq Require Import ZArith.\nFrom CommonLib Require Import FloorI64.\n'
        'Lemma bad : common_floor_i64_observationb 66578 66579 66578 = true.\n'
        'Proof. vm_compute. reflexivity. Qed.\n')
    p = coq(bad, 'provider_negative')
    gate('provider output mutation rejected', p.returncode != 0 and 'Unable to unify' in p.stderr)
    unsigned_nums = [n for n in nums if n >= 0]
    unsigned_input = ''.join(str(n)+'\n' for n in unsigned_nums)
    (run/'unsigned_integers.txt').write_text(unsigned_input)
    state['unsigned_integer_cases'] = len(unsigned_nums)
    body = re.sub(r'/\*.*?\*/|^#[^\n]*$', '', (lib/'floor_u64.c').read_text(), flags=re.S | re.M)
    gate('unsigned host provider body exact', norm(body) == 'unsigned long long qcp_floor_u64(unsigned long long x) { return (unsigned long long) floor((double) x); }')
    unsigned_data = []
    for opt in ('-O0', '-O2'):
        exe = run/('unsigned_provider_'+opt[1:])
        cmd = [toolpaths['gcc'], opt, '-std=c11', '-fno-builtin', '-frounding-math', '-ffp-contract=off',
               lib/'floor_u64_probe.c', lib/'floor_u64.c', '-o', exe, '-lm', '-ldl']
        gate('build unsigned provider body '+opt, call(cmd, 'build_unsigned_provider_'+opt[1:]).returncode == 0)
        p = call([exe, toolpaths['libm']], 'unsigned_provider_'+opt[1:], input=unsigned_input)
        gate('execute unsigned provider body '+opt, p.returncode == 0)
        rows = [tuple(map(int, row.split())) for row in p.stdout.splitlines()]
        gate('complete unsigned provider observations '+opt,
             len(rows) == len(unsigned_nums)*4 and {(x,m) for x,m,y,z in rows} == {(x,m) for x in unsigned_nums for m in range(4)})
        unsigned_data.extend((x,y,z) for x,m,y,z in rows)
    unsigned_unique = sorted(set(unsigned_data))
    state['unsigned_provider_observations'] = len(unsigned_data)
    state['unsigned_provider_unique_triples'] = len(unsigned_unique)
    unsigned_diffs = []
    for i in range(32):
        f = lib/('DiffUnsignedProvider%02d.v' % i)
        rows = unsigned_unique[i::32]
        f.write_text('From Coq Require Import ZArith List Bool.\nFrom CommonLib Require Import FloorU64.\n'
            'Import ListNotations. Local Open Scope Z_scope.\n'
            'Definition rows : list (Z * Z * Z) := ['+';'.join('(%d,%d,%d)' % row for row in rows)+'].\n'
            'Lemma ok : forallb (fun row => let \'(x,y,z) := row in common_floor_u64_observationb x y z) rows = true.\n'
            'Proof. vm_compute. reflexivity. Qed.\n'
            'Lemma checked : Forall (fun row => let \'(x,y,z) := row in common_floor_u64_model x = y /\\ common_floor_u64_model x = z) rows.\n'
            'Proof. apply common_floor_u64_rows_sound. exact ok. Qed.\n')
        unsigned_diffs.append(f)
    with ThreadPoolExecutor(a.jobs) as ex:
        results = list(ex.map(lambda f: coq(f, f.stem), unsigned_diffs))
    gate('unsigned provider observations equal Coq conversion model', all(p.returncode == 0 for p in results))
    bad = lib/'UnsignedProviderNegative.v'
    bad.write_text('From Coq Require Import ZArith.\nFrom CommonLib Require Import FloorU64.\n'
        'Lemma bad : common_floor_u64_observationb 66578 66579 66578 = true.\n'
        'Proof. vm_compute. reflexivity. Qed.\n')
    p = coq(bad, 'unsigned_provider_negative')
    gate('unsigned provider output mutation rejected', p.returncode != 0 and 'Unable to unify' in p.stderr)
    data = []
    for opt in ('-O0', '-O2'):
        exe = run/('floor_'+opt[1:])
        cmd = [toolpaths['gcc'], opt, '-std=c11', '-fno-builtin', '-frounding-math', '-ffp-contract=off',
               lib/'floor_probe.c', '-o', exe, '-lm', '-ldl']
        gate('build real libm '+opt, call(cmd, 'build_floor_'+opt[1:]).returncode == 0)
        p = call([exe, toolpaths['libm']], 'floor_'+opt[1:], input=(run/'integers.txt').read_text())
        gate('execute real libm '+opt, p.returncode == 0)
        rows = [line.split() for line in p.stdout.splitlines()]
        gate('complete real libm observations '+opt, len(rows) == len(nums)*4+1)
        obs = {}
        for row in rows:
            n, mode, x, y = row
            x, y = int(x), int(y)
            if n == 'zero':
                assert x == y == 2**63
            else:
                n, mode = int(n), int(mode)
                assert n in nums and mode in range(4) and x == y
                assert (n, mode) not in obs
                obs[n, mode] = (x, y)
            data.append((x, y))
        assert len(obs) == len(nums)*4
    # Every real output enters a freshly generated Coq check of the executable model.
    # Integer-valued inputs are checked by the mathematical theorem above; here the
    # exact bit representation returned by the real library must match Flocq.
    unique = sorted(set(data))
    state['observations'] = len(data)
    state['unique_bit_pairs'] = len(unique)
    diffs = []
    for i in range(32):
        pairs = unique[i::32]
        f = lib/('DiffFloor%02d.v' % i)
        f.write_text('From Coq Require Import ZArith List Bool.\nFrom SimpleC.SL Require Import FloatLib.\n'
                     'From CommonLib Require Import FloorModel.\nImport ListNotations. Local Open Scope Z_scope.\n'
                     'Definition rows : list (Z * Z) := ['+';'.join('(%d,%d)' % xy for xy in pairs)+'].\n'
                     'Definition check : bool := forallb (fun xy => Z.eqb (bits_of_fp64 (common_floor_exec (fp64_of_bits (fst xy)))) (snd xy)) rows.\n'
                     'Lemma ok : check = true. Proof. vm_compute. reflexivity. Qed.\n')
        diffs.append(f)
    with ThreadPoolExecutor(a.jobs) as ex:
        results = list(ex.map(lambda f: coq(f, f.stem), diffs))
    gate('all regenerated Coq libm comparisons', all(p.returncode == 0 for p in results))
    bad = lib/'DiffNegative.v'
    x, y = unique[-1]
    bad.write_text('From Coq Require Import ZArith.\nFrom SimpleC.SL Require Import FloatLib.\n'
                   'From CommonLib Require Import FloorModel.\nLocal Open Scope Z_scope.\n'
                   'Lemma bad : bits_of_fp64 (common_floor_exec (fp64_of_bits %d)) = %d.\n'
                   'Proof. vm_compute. reflexivity. Qed.\n' % (x, y ^ 1))
    p = coq(bad, 'negative')
    gate('corrupt output rejected by Coq', p.returncode != 0 and 'Unable to unify' in p.stderr)
    exe = run/'helpers'
    gate('build original helper bodies', call([toolpaths['gcc'], '-O2', '-I', repo/'benchmark/XNNPACK',
         lib/'helper_probe.c', '-o', exe], 'build_helpers').returncode == 0)
    p = call([exe], 'helpers')
    gate('run original helper bodies', p.returncode == 0)
    rows = [list(map(int, s.split())) for s in p.stdout.splitlines()]
    gate('complete helper observations', len(rows) == 234)
    helper = lib/'DiffHelpers.v'
    helper.write_text('From Coq Require Import ZArith List Bool.\nFrom CommonLib Require Import CommonLib.\n'
       'Import ListNotations. Local Open Scope Z_scope.\n'
       'Definition rows : list (Z * Z * list Z) := ['+';'.join('(%d,%d,[%s])' % (v,n,';'.join(map(str,bs))) for v,n,*bs in rows)+'].\n'
       'Definition eqs (a b : list Z) := forallb (fun xy => Z.eqb (fst xy) (snd xy)) (combine a b) && Nat.eqb (length a) (length b).\n'
       'Lemma ok : forallb (fun row => let \'(v,n,bs) := row in eqs bs (le_bytes_u v n) && eqs (map s8c bs) (le_bytes_s v n)) rows = true.\n'
       'Proof. vm_compute. reflexivity. Qed.\n')
    gate('Coq helper regression', coq(helper, 'DiffHelpers').returncode == 0)
    checked = ['common_integer_generic', 'common_fp64_of_Z_exact', 'common_floor_integer', 'common_floor_contract',
               'common_floor_c09_range', 'common_floor_witness', 'common_floor_exec_exact', 'common_floor_exec_model',
               'common_fp64_eq_finite', 'common_floor_qcp_contract']
    checked += ['common_floor_i64_exact', 'common_floor_i64_cast_safe', 'common_floor_i64_contract',
                'common_floor_i64_witness', 'common_floor_i64_observation_sound', 'common_floor_i64_rows_sound']
    checked += ['common_floor_u64_exact', 'common_floor_u64_cast_safe', 'common_floor_u64_contract',
                'common_floor_u64_witness', 'common_floor_u64_observation_sound', 'common_floor_u64_rows_sound']
    imports = ['From CommonLib Require Import FloorModel FloorI64 FloorU64 CommonLib DiffHelpers.']
    imports += ['From CommonLib Require Import '+f.stem+'.' for f in unsigned_diffs]
    imports += ['From CommonLib Require Import '+f.stem+'.' for f in provider_diffs]
    imports += ['From CommonLib Require Import '+f.stem+'.' for f in diffs]
    checks = ['Print Assumptions '+n+'.' for n in checked]
    checks += ['Print Assumptions '+f.stem+'.ok.' for f in diffs]
    checks += ['Print Assumptions DiffHelpers.ok.']
    checks += ['Print Assumptions '+f.stem+'.checked.' for f in provider_diffs]
    checks += ['Print Assumptions '+f.stem+'.checked.' for f in unsigned_diffs]
    audit = lib/'Audit.v'
    audit.write_text('\n'.join(imports+checks)+'\n')
    p = coq(audit, 'assumptions')
    allowed = {s.split('#')[0].strip() for s in (lib/'assumptions-allowlist.STANDARD.txt').read_text().splitlines() if s.split('#')[0].strip()}
    axioms = set()
    active = False
    for line in p.stdout.splitlines():
        if line == 'Axioms:':
            active = True
        elif line.startswith(('Closed under', 'File ', 'Warning')):
            active = False
        elif active:
            m = re.match(r'^(\S+)\s*:', line)
            if m:
                axioms.add(m.group(1))
    state['assumptions'] = sorted(axioms)
    gate('all theorem assumptions allowed', p.returncode == 0 and axioms <= allowed and 'addr_of_arrow_field_inv' not in p.stdout,
         sorted(axioms-allowed))
    state['rc'] = 0
except Exception as e:
    state['error'] = str(e)
    print(str(e), file=sys.stderr)
finally:
    state['end'] = time.time()
    record()
sys.exit(state['rc'])
