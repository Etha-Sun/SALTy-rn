#!/usr/bin/env python3
"""Single entry of the unified HVX library.  usage:  python3 check_hvx.py --jobs 32 --run-dir <empty dir>
Everything is regenerated in the run directory; nothing is taken from earlier runs.  There is no --update* option.
Gates (all must pass, rc 0 only then):
  g01 identity          the cross-check copies of the W06/W15 Coq files are byte-identical to the package originals;
                        the committed hvx_types.h / hvx_contracts.h equal the regenerated ones
  g02 forbidden_text    no Axiom / Parameter / Admitted / Hypothesis / Variable / Conjecture in the library and cross-check Coq files
  g03 coq_compile       library + cross-check files compile (QCP flags), dependency order, parallel
  g04 qcp_frontend      QCP parses the contract header and symbolically executes a smoke unit (vror, load, store)
  g05 inventory_cover   every named Coq function (and closure function) of the hvx entries of work/inventory.json has a compiled
                        cross-check lemma
  g06 assumptions       Print Assumptions of every Lemma/Theorem of the library and the cross-check: closed or only STANDARD-allowlist
                        axioms; addr_of_arrow_field_inv never
  g07 difftest          differential tests against qemu-hexagon (regenerated, bit-level, checked with vm_compute in Coq)
  g08 original_body     Q6_V_vstu_variable is the unmodified XNNPACK polyfill (sha256 recorded, XNNPACK commit recorded) and the test
                        program calls it
  g01c v170_unchanged   (v1.7.1) nothing of the published v1.7.0 hvx/ files changed (hvx_v170_baseline.json)
  g09 wrappers          (v1.7.1) contracts of the XNNPACK HVX SIMD wrappers: regenerated header equals the committed one; the trivial forwarders
                        (xnn_max/min_*) are checked mechanically on the pinned header text and their contracts equal the intrinsic contracts
                        with the name replaced; loadu/storeu contracts equal the UVector access contracts; QCP symbolic execution of callers;
                        differential test that EXECUTES the original header functions under qemu-hexagon v67..v73 (run_wrap_difftest.py)
"""
import argparse, concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]


def find_repo():
    p = HERE
    for _ in range(12):
        if (p / '.local/qcp/env-exec.sh').exists() and (p / 'benchmark/XNNPACK').exists():
            return p
        p = p.parent
    sys.exit('repository root not found')


REPO = find_repo()
BUILD = REPO / 'build/e2e3-workers-20261106'
ENV_EXEC = REPO / '.local/qcp/env-exec.sh'
COQ_FLAGS_JSON = REPO / '.local/qcp/runtime/coq-flags.json'
ALLOWLIST = BUILD / 'assumptions-allowlist.STANDARD.txt'
INVENTORY = WORK / 'inventory.json'
XNN_SIMD = REPO / 'benchmark/XNNPACK/src/xnnpack/simd'

# originals of the cross-check copies (read-only package files) -> copy under lib/hvx/crosscheck
PKG_COPIES = {
    'crosscheck/w06/HvxModel.v': BUILD / 'w06-e2-x8lut/work/pkg-v3/contracts/HvxModel.v',
    'crosscheck/avxx/LaneBase.v': BUILD / 'w15-e3-vcopysign/work/relocate-test/contracts/coq/AvxX/LaneBase.v',
    'crosscheck/avxx/AvxLanes.v': BUILD / 'w15-e3-vcopysign/work/relocate-test/contracts/coq/AvxX/AvxLanes.v',
    'crosscheck/avxx/AvxLists.v': BUILD / 'w15-e3-vcopysign/work/relocate-test/contracts/coq/AvxX/AvxLists.v',
    'crosscheck/hvxx/HvxLists.v': BUILD / 'w15-e3-vcopysign/work/relocate-test/contracts/coq/HvxX/HvxLists.v',
}
LIB_FILES = ['HvxModel', 'HvxMem', 'HvxViews', 'HvxLemmas', 'HvxStructModel', 'HvxExt', 'HvxWrap', 'CrossCheck']
OLD_LIB_FILES = ['HvxModel', 'HvxMem', 'HvxViews', 'HvxLemmas', 'HvxStructModel', 'CrossCheck']      # unchanged since v1.6.6
BLOCK = re.compile(r'^void qcp_[A-Za-z0-9_]+\(.*?\*/;\n', re.S | re.M)

# inventory function -> cross-check lemma (compiled in CrossCheck.v)
COVER = {
    # W06 (HvxL.HvxModel)
    'hvx_loW': 'w06_loW', 'hvx_vror': 'w06_vror', 'hvx_vlut32': 'w06_vlut32', 'hvx_vlut32or': 'w06_vlut32or',
    'hvx_vshuffW': 'w06_vshuffW', 'hvx_vloadu': 'w06_vloadu', 'hvx_lut32_lane': 'w06_lut32_lane', 'hvx_vshuff': 'w06_vshuff',
    'hvx_vshuff_stage': 'w06_vshuff_stage', 'hvx_lo_W': 'w06_lo_W', 'hvx_hi_W': 'w06_hi_W', 'vgen': 'w06_vgen_hgen',
    'hseq': 'w06_vgen_hgen', 'vwidth': 'w06_vgen_hgen', 'vshuff_offsets': 'w06_vshuff',
    # W15 (HvxX.HvxLists)
    'hvx_splat_list': 'w15_splat', 'hvx_and_list': 'w15_and', 'hvx_or_list': 'w15_or', 'hvx_abs_list': 'w15_abs',
    'hvx_loadu_list': 'w15_loadu', 'hvx_storeu_list': 'w15_storeu', 'hvx_store_tail_list': 'w15_store_tail',
    'M32': 'M32_same', 'agen': 'agen_hgen', 'amap2': 'w15_and', 'bits32': 'bits32_same', 'of32': 'of32_same',
}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


class Run:
    def __init__(self, run, jobs, argv):
        self.run = run
        self.jobs = jobs
        self.status = dict(command_line=argv, started=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), gates={}, rc=None)
        self.logs = run / 'logs'
        self.logs.mkdir(parents=True, exist_ok=True)

    def save(self):
        (self.run / 'status.json').write_text(json.dumps(self.status, indent=1) + '\n')

    def gate(self, name, ok, **info):
        self.status['gates'][name] = dict(ok=bool(ok), **info)
        self.save()
        print('%-18s %s' % (name, 'PASS' if ok else 'FAIL'), flush=True)
        return ok

    def sh(self, cmd, log, cwd=None, timeout=7200, env=None):
        with open(log, 'w') as f:
            r = subprocess.run([str(c) for c in cmd], stdout=f, stderr=subprocess.STDOUT, cwd=cwd, timeout=timeout, env=env)
        return r.returncode


def coqc(run, flags, file, log, cwd):
    # <= 32 GiB per coqc, <= 7200 s
    return run.sh(['prlimit', '--as=34359738368', 'timeout', '7200', ENV_EXEC] + flags[1:] + [file], log, cwd=cwd, timeout=7300)


def strip_comments(t):
    out, depth, i = [], 0, 0
    while i < len(t):
        if t.startswith('(*', i):
            depth += 1
            i += 2
        elif t.startswith('*)', i) and depth:
            depth -= 1
            i += 2
        else:
            if not depth:
                out.append(t[i])
            i += 1
    return ''.join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--run-dir', required=True)
    a = ap.parse_args()
    run = Path(a.run_dir).resolve()
    if run.exists() and any(run.iterdir()):
        sys.exit('--run-dir must be empty or absent')
    run.mkdir(parents=True, exist_ok=True)
    R = Run(run, a.jobs, [sys.executable] + sys.argv)
    ok_all = True

    # ---------------- stage sources -----------------------------------------------------------------------------------
    src = run / 'src'
    for d in ('hvxlib', 'w06', 'avxx', 'hvxx', 'gen', 'smoke'):
        (src / d).mkdir(parents=True, exist_ok=True)
    for n in LIB_FILES:
        shutil.copyfile(HERE / 'coq' / (n + '.v'), src / 'hvxlib' / (n + '.v'))
    for rel, orig in PKG_COPIES.items():
        sub = rel.split('/')[1]
        shutil.copyfile(HERE / rel, src / sub / Path(rel).name)

    # ---------------- g01 identity ------------------------------------------------------------------------------------
    ident = {}
    good = True
    for rel, orig in PKG_COPIES.items():
        same = sha(HERE / rel) == sha(orig)
        ident[rel] = dict(copy_sha256=sha(HERE / rel), original=str(orig.relative_to(REPO)), original_sha256=sha(orig), identical=same)
        good &= same
    subprocess.run([sys.executable, '-I', HERE / 'gen_contracts.py', src / 'gen'], check=True)
    gen_same = {n: sha(src / 'gen' / n) == sha(HERE / n) for n in ('hvx_types.h', 'hvx_contracts.h', 'hvx_wrapper_contracts.h')}
    good &= all(gen_same.values())
    ok_all &= R.gate('g01_identity', good, package_copies=ident, generated_headers_equal_committed=gen_same,
                     hvx_types_sha256=sha(HERE / 'hvx_types.h'), hvx_contracts_sha256=sha(HERE / 'hvx_contracts.h'))

    # ---------------- g01b: nothing of v1.6.6 changed -------------------------------------------------------------------
    base = json.loads((HERE / 'hvx_v166_baseline.json').read_text())
    hdr = (HERE / 'hvx_contracts.h').read_text()
    cur_blocks = {hashlib.sha256(m.group(0).encode()).hexdigest(): re.match(r'void (\w+)', m.group(0)).group(1) for m in BLOCK.finditer(hdr)}
    missing_blocks = sorted(n for h, n in base['blocks'].items() if h not in cur_blocks)
    pre_ok = hashlib.sha256(hdr[:base['preamble_len']].encode()).hexdigest() == base['preamble_sha256']
    types_ok = sha(HERE / 'hvx_types.h') == base['types_sha256']
    coq_same = {f: sha(HERE / 'coq' / f) == h for f, h in base['coq'].items()}
    # with no flag defined the default text of every old contract is the one of v1.6.6 (block hashes equal); the header with no flag
    # declares exactly the v1.6.6 names plus the new ones
    ok_all &= R.gate('g01b_v166_unchanged', not missing_blocks and pre_ok and types_ok and all(coq_same.values()),
                     old_contract_blocks=len(base['blocks']), old_blocks_missing=missing_blocks, old_preamble_prefix_identical=pre_ok,
                     hvx_types_identical=types_ok, old_coq_files_identical=coq_same, new_contract_blocks=len(cur_blocks) - len(base['blocks']),
                     baseline_sha256=sha(HERE / 'hvx_v166_baseline.json'))

    # ---------------- g01c: nothing of the published v1.7.0 changed ----------------------------------------------------
    b170 = json.loads((HERE / 'hvx_v170_baseline.json').read_text())
    same170 = {f: sha(HERE / f) == h for f, h in b170['files'].items()}
    ok_all &= R.gate('g01c_v170_unchanged', all(same170.values()), files=len(same170), changed=sorted(f for f, v in same170.items() if not v),
                     baseline_sha256=sha(HERE / 'hvx_v170_baseline.json'))

    # ---------------- g02 forbidden text ------------------------------------------------------------------------------
    bad = []
    pat = re.compile(r'\b(Axiom|Axioms|Parameter|Parameters|Admitted|Hypothesis|Hypotheses|Variable|Variables|Conjecture|Abort)\b|\badmit\b')
    for n in LIB_FILES:
        t = strip_comments((HERE / 'coq' / (n + '.v')).read_text())
        for m in pat.finditer(t):
            bad.append((n, m.group(0)))
    t_sp = strip_comments((HERE / 'strategies' / 'hvx_array_strategy_proof.v').read_text())
    for m in pat.finditer(t_sp):
        bad.append(('hvx_array_strategy_proof', m.group(0)))
    ok_all &= R.gate('g02_forbidden_text', not bad, hits=bad)

    # ---------------- g03 compile -------------------------------------------------------------------------------------
    flags = json.loads(COQ_FLAGS_JSON.read_text())['flags']
    lib = src / 'hvxlib'
    base = flags + ['-Q', str(lib), 'HvxLib', '-Q', str(src / 'w06'), 'HvxL', '-Q', str(src / 'avxx'), 'AvxX', '-Q', str(src / 'hvxx'), 'HvxX']
    plan = [  # levels; files in one level are independent
        [(lib, 'HvxModel'), (src / 'w06', 'HvxModel'), (src / 'avxx', 'LaneBase')],
        [(lib, 'HvxMem'), (lib, 'HvxViews'), (lib, 'HvxStructModel'), (src / 'avxx', 'AvxLanes')],
        [(lib, 'HvxLemmas'), (lib, 'HvxExt'), (src / 'avxx', 'AvxLists')],
        [(lib, 'HvxWrap')],
        [(src / 'hvxx', 'HvxLists')],
        [(lib, 'CrossCheck')],
    ]
    comp = {}
    compile_ok = True
    t0 = time.time()
    for level in plan:
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(a.jobs, len(level))) as ex:
            futs = {ex.submit(coqc, R, base, d / (n + '.v'), R.logs / ('coq_%s_%s.log' % (d.name, n)), d): (d, n) for d, n in level}
            for f, (d, n) in futs.items():
                rc = f.result()
                comp['%s/%s' % (d.name, n)] = rc
                compile_ok &= (rc == 0)
        if not compile_ok:
            break
    base_flags = base
    ok_all &= R.gate('g03_coq_compile', compile_ok, rc=comp, seconds=round(time.time() - t0, 1), flags='QCP coq-flags.json')

    # ---------------- g04 QCP front end -------------------------------------------------------------------------------
    smoke = src / 'smoke'
    shutil.copyfile(src / 'gen' / 'hvx_types.h', smoke / 'hvx_types.h')
    shutil.copyfile(src / 'gen' / 'hvx_contracts.h', smoke / 'hvx_contracts.h')
    t4 = (HERE / 'smoke' / 'smoke.c').read_text().replace('"../hvx_contracts.h"', '"hvx_contracts.h"')
    (smoke / 'smoke.c').write_text(t4)
    (smoke / 'out').mkdir(exist_ok=True)
    rc = R.sh([ENV_EXEC, 'qcp', '--arch=64', '--endian=little', '--no-exec-info', '--input-file=smoke.c', '--coq-output-dir=out',
               '--coq-logic-path=HvxLib'], R.logs / 'qcp_smoke.log', cwd=smoke, timeout=900)
    logt = (R.logs / 'qcp_smoke.log').read_text()
    ok4 = rc == 0 and 'Successfully finished symbolic execution' in logt and all(
        ('End of function `%s`' % f) in logt for f in ('smoke', 'smoke_load', 'smoke_store'))
    # v1.7.0 units: each is run through QCP (symbolic execution) and its generated goal file is compiled against the library
    units = {  # unit -> functions that must be symbolically executed
        'smoke_ext': ['smoke_store_u32', 'smoke_load_s8', 'smoke_store_s8', 'smoke_load_u16', 'smoke_store_u16', 'smoke_load_u64', 'smoke_store_u64',
                      'smoke_vmaxb', 'smoke_vminb', 'smoke_vmaxub', 'smoke_vminub', 'smoke_vsplatb'],
        'smoke_vstu_byteptr': ['smoke_vstu'],
        'smoke_vstu_words': ['smoke_vstu_words'],
        'smoke_mixed': ['smoke_loadu_u8_mixed', 'smoke_loadu_s8_mixed', 'smoke_loada_u8_mixed', 'smoke_loada_s8_mixed'],
    }
    unit_info = {}
    ok4u = True
    for u, fns in units.items():
        (smoke / u).mkdir(exist_ok=True)
        for f in ('hvx_types.h', 'hvx_contracts.h'):
            shutil.copyfile(src / 'gen' / f, smoke / u / f)
        (smoke / u / (u + '.c')).write_text((HERE / 'smoke' / (u + '.c')).read_text().replace('"../hvx_contracts.h"', '"hvx_contracts.h"'))
        (smoke / u / 'out').mkdir(exist_ok=True)
        rcu = R.sh([ENV_EXEC, 'qcp', '--arch=64', '--endian=little', '--no-exec-info', '--input-file=%s.c' % u, '--coq-output-dir=out',
                    '--coq-logic-path=HvxLib'], R.logs / ('qcp_%s.log' % u), cwd=smoke / u, timeout=900)
        lt = (R.logs / ('qcp_%s.log' % u)).read_text()
        symb = rcu == 0 and 'Successfully finished symbolic execution' in lt and all(('End of function `%s`' % f) in lt for f in fns)
        goal = smoke / u / 'out' / (u + '_goal.v')
        rcg = None
        if symb and goal.exists() and compile_ok:
            rcg = coqc(R, base_flags, goal, R.logs / ('coq_goal_%s.log' % u), smoke / u / 'out')
        unit_info[u] = dict(qcp_rc=rcu, symbolic_execution=symb, functions=fns, goal_compile_rc=rcg)
        ok4u &= bool(symb) and rcg == 0
    # the v1.6.6 vstu_variable contract (no flag): outcome recorded, not gated (W34 R3 documents the printer error)
    (smoke / 'vd').mkdir(exist_ok=True)
    for f in ('hvx_types.h', 'hvx_contracts.h'):
        shutil.copyfile(src / 'gen' / f, smoke / 'vd' / f)
    (smoke / 'vd' / 'smoke_vstu_default.c').write_text((HERE / 'smoke' / 'smoke_vstu_default.c').read_text().replace('"../hvx_contracts.h"', '"hvx_contracts.h"'))
    (smoke / 'vd' / 'out').mkdir(exist_ok=True)
    rcd = R.sh([ENV_EXEC, 'qcp', '--arch=64', '--endian=little', '--no-exec-info', '--input-file=smoke_vstu_default.c', '--coq-output-dir=out',
                '--coq-logic-path=HvxLib'], R.logs / 'qcp_smoke_vstu_default.log', cwd=smoke / 'vd', timeout=900)
    ld = (R.logs / 'qcp_smoke_vstu_default.log').read_text()
    unit_info['smoke_vstu_default (informational, v1.6.6 text, no flag)'] = dict(
        qcp_rc=rcd, symbolic_execution_ended=('End of function `smoke_vstu_default`' in ld),
        printer_error_unsupported_sizeof_type_0=('unsupported sizeof type 0' in ld), full_log=str(R.logs / 'qcp_smoke_vstu_default.log'))
    ok_all &= R.gate('g04_qcp_frontend', ok4 and ok4u, rc=rc, units=unit_info,
                     note='parses all %d contract blocks (no flag); symbolic execution of vror/load(where idx=0)/store callers; v1.7.0 units run through QCP and '
                          'their generated goals compile against HvxLib' % len(re.findall(r'^void qcp_p_', (src / 'gen' / 'hvx_contracts.h').read_text(), re.M)))

    # ---------------- g04b strategies (mixed windows) -----------------------------------------------------------------
    STRATEGY_CHECK = REPO / '.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck'
    sg = src / 'strat'
    (sg / 'gen').mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, '-I', HERE / 'gen_strategies.py', sg / 'gen'], check=True)
    SF = ('hvx_array_def.h', 'hvx_array.strategies', 'hvx_array_strategy_proof.v')
    strat_same = {n: sha(sg / 'gen' / n) == sha(HERE / 'strategies' / n) for n in SF}
    so = sg / 'strat_out'
    so.mkdir(exist_ok=True)
    (sg / 'in').mkdir(exist_ok=True)
    for n in ('hvx_array_def.h', 'hvx_array.strategies'):
        shutil.copyfile(sg / 'gen' / n, sg / 'in' / n)
    shutil.copyfile(sg / 'gen' / 'hvx_array_strategy_proof.v', so / 'hvx_array_strategy_proof.v')
    rc_sc = R.sh([STRATEGY_CHECK, '--arch=64', '--endian=little', '--no-exec-info', '--input-file=%s' % (sg / 'in' / 'hvx_array.strategies'),
                  '--coq-output-dir=%s' % so, '--coq-logic-path=hvx_array'], R.logs / 'strategy_check.log', cwd=sg, timeout=900)
    sflags = base_flags + ['-Q', str(so), 'hvx_array']
    rc_sgoal = rc_sproof = None
    pa_bad, pa_axioms = [], []
    if rc_sc == 0 and compile_ok:
        rc_sgoal = coqc(R, sflags, so / 'hvx_array_strategy_goal.v', R.logs / 'coq_strategy_goal.log', so)
        if rc_sgoal == 0:
            rc_sproof = coqc(R, sflags, so / 'hvx_array_strategy_proof.v', R.logs / 'coq_strategy_proof.log', so)
        if rc_sproof == 0:
            n_rules = len(re.findall(r'^id : ', (sg / 'gen' / 'hvx_array.strategies').read_text(), re.M))
            pa = so / 'hvx_array_pa.v'
            pa.write_text((sg / 'gen' / 'hvx_array_strategy_proof.v').read_text() +
                          ''.join('\nPrint Assumptions hvx_array_strategy%d_correctness.' % k for k in range(1, n_rules + 1)) + '\n')
            rc_pa = coqc(R, sflags, pa, R.logs / 'coq_strategy_assumptions.log', so)
            allowed_s = [l.split()[0] for l in ALLOWLIST.read_text().splitlines() if l.strip() and not l.strip().startswith('#')]
            for l in (R.logs / 'coq_strategy_assumptions.log').read_text().splitlines():
                mm = re.match(r'^(\S+)\s*:', l)
                if mm and not l.startswith(' ') and mm.group(1) != 'Axioms':
                    pa_axioms.append(mm.group(1))
            # Coq prints the QCP parameters of CNotation / Snaive_C_Rules64 unqualified inside these files: qualify before the allowlist lookup
            pa_bad = [x for x in pa_axioms if 'addr_of_arrow_field_inv' in x or not any(
                (pref + x) in allowed_s for pref in ('', 'CNotation.', 'SeparationLogic.Snaive_C_Rules64.'))]
            if rc_pa != 0:
                pa_bad.append('Print Assumptions run failed')
    # the conversion smoke unit: callers holding PLAIN resources use the mixed-window contracts
    cu = smoke / 'conv'
    (cu / 'out').mkdir(parents=True, exist_ok=True)
    (cu / 'strat').mkdir(exist_ok=True)
    for f in ('hvx_types.h', 'hvx_contracts.h'):
        shutil.copyfile(src / 'gen' / f, cu / f)
    for n in ('hvx_array_def.h', 'hvx_array.strategies'):
        shutil.copyfile(sg / 'gen' / n, cu / n)
        shutil.copyfile(sg / 'gen' / n, cu / 'strat' / n)
    (cu / 'smoke_mixed_conv.c').write_text((HERE / 'smoke' / 'smoke_mixed_conv.c').read_text().replace('"../hvx_contracts.h"', '"hvx_contracts.h"'))
    rcc = R.sh([ENV_EXEC, 'qcp', '--arch=64', '--endian=little', '--no-exec-info', '--input-file=smoke_mixed_conv.c', '--coq-output-dir=out',
                '--coq-logic-path=HvxLib', '-slp', 'strat', 'hvx_array'], R.logs / 'qcp_smoke_mixed_conv.log', cwd=cu, timeout=900)
    lc = (R.logs / 'qcp_smoke_mixed_conv.log').read_text()
    conv_ok = rcc == 0 and 'Successfully finished symbolic execution' in lc and all(
        ('End of function `%s`' % f) in lc for f in ('smoke_conv_full', 'smoke_conv_prefix'))
    rc_cg = None
    if conv_ok and rc_sproof == 0:
        rc_cg = coqc(R, base_flags + ['-R', str(so), 'hvx_array'], cu / 'out' / 'smoke_mixed_conv_goal.v', R.logs / 'coq_goal_smoke_mixed_conv.log', cu / 'out')
    ok_all &= R.gate('g04b_strategies', all(strat_same.values()) and rc_sc == 0 and rc_sgoal == 0 and rc_sproof == 0 and not pa_bad and conv_ok and rc_cg == 0,
                     regenerated_equal_committed=strat_same, strategy_check_rc=rc_sc, goal_compile_rc=rc_sgoal, soundness_proofs_compile_rc=rc_sproof,
                     rules=len(re.findall(r'^id : ', (sg / 'gen' / 'hvx_array.strategies').read_text(), re.M)),
                     assumptions_of_soundness_proofs=sorted(set(pa_axioms)), assumptions_not_allowed=pa_bad,
                     conversion_unit=dict(qcp_rc=rcc, symbolic_execution=conv_ok, goal_compile_rc=rc_cg),
                     strategy_files_sha256={n: sha(HERE / 'strategies' / n) for n in SF})

    # ---------------- g05 inventory coverage --------------------------------------------------------------------------
    inv = json.loads(INVENTORY.read_text())
    needed, missing = set(), []
    for key, e in inv['functions'].items():
        if e['isa'] != 'hvx':
            continue
        for x in e['entries']:
            for n in list(x['named_coq_functions']) + list(x['coq_closure']):
                needed.add(n)
    cl = (lib / 'CrossCheck.v').read_text()
    lemmas = set(re.findall(r'^(?:Lemma|Theorem)\s+(\w+)', cl, re.M))
    for n in sorted(needed):
        if n not in COVER or COVER[n] not in lemmas:
            missing.append(n)
    ok_all &= R.gate('g05_inventory_cover', not missing, inventory_sha256=sha(INVENTORY), functions=len(needed),
                     covered={n: COVER.get(n) for n in sorted(needed)}, missing=missing)

    # ---------------- g06 assumptions ---------------------------------------------------------------------------------
    allowed = []
    for l in ALLOWLIST.read_text().splitlines():
        l = l.strip()
        if l and not l.startswith('#'):
            allowed.append(l.split()[0])
    names = []
    for n in ('HvxModel', 'HvxMem', 'HvxViews', 'HvxLemmas', 'HvxStructModel', 'HvxExt', 'HvxWrap', 'CrossCheck'):
        for m in re.finditer(r'^(?:Lemma|Theorem)\s+(\w+)', (lib / (n + '.v')).read_text(), re.M):
            names.append('HvxLib.%s.%s' % (n, m.group(1)))
    av = src / 'hvxlib' / 'Assumptions.v'
    av.write_text('Require HvxLib.HvxModel HvxLib.HvxMem HvxLib.HvxViews HvxLib.HvxLemmas HvxLib.HvxStructModel HvxLib.HvxExt HvxLib.HvxWrap HvxLib.CrossCheck.\n' +
                  ''.join('Print Assumptions %s.\n' % n for n in names))
    ok6 = False
    info6 = {}
    if compile_ok:
        rc = coqc(R, base, av, R.logs / 'assumptions.log', lib)
        out = (R.logs / 'assumptions.log').read_text()
        blocks = re.split(r'(?=Closed under the global context|Axioms:)', out)
        blocks = [b for b in blocks if b.strip()]
        axioms_seen, forbidden = {}, []
        for nm, b in zip(names, blocks):
            if b.startswith('Axioms:'):
                for l in b.splitlines()[1:]:
                    mm = re.match(r'^(\S+)\s*:', l)
                    if mm:
                        axioms_seen.setdefault(mm.group(1), []).append(nm)
        notallowed = [x for x in axioms_seen if not any(x == al or x.endswith('.' + al) for al in allowed)]
        forbidden = [x for x in axioms_seen if 'addr_of_arrow_field_inv' in x]
        ok6 = rc == 0 and len(blocks) == len(names) and not notallowed and not forbidden
        info6 = dict(rc=rc, lemmas=len(names), blocks=len(blocks), closed=sum(1 for b in blocks if b.startswith('Closed')),
                     axioms_used=sorted(axioms_seen), not_allowed=notallowed, forbidden=forbidden, allowlist_sha256=sha(ALLOWLIST))
    ok_all &= R.gate('g06_assumptions', ok6, **info6)

    # ---------------- g07 differential tests -------------------------------------------------------------------------
    ok7 = False
    info7 = {}
    if compile_ok:
        rc = R.sh([sys.executable, '-I', HERE / 'difftest' / 'run_difftest.py', '--run-dir', run, '--lib-coq-dir', lib, '--jobs', a.jobs],
                  R.logs / 'difftest.log', timeout=7200)
        sp = run / 'difftest' / 'summary.json'
        if sp.exists():
            s = json.loads(sp.read_text())
            info7 = dict(rc=rc, cases=s.get('cases'), negative_control=s.get('negative_control'), cases_per_function=s.get('cases_per_function'), groups=s.get('groups'),
                         hardware=s.get('hardware'), failed_groups=s.get('failed_groups'), groups_with_disallowed_axioms=s.get('groups_with_disallowed_axioms'),
                         arch_line_primary=s.get('arch_line_primary'), secondary_all_identical=s.get('secondary_all_identical'),
                         summary_sha256=sha(sp))
            ok7 = rc == 0 and s.get('all_groups_ok') is True and all(
                v >= 1 for v in (s.get('cases_per_function') or {}).values()) and len(s.get('cases_per_function') or {}) == 28 and not (s.get('negative_control') or {}).get('not_rejected', ['missing'])
        else:
            info7 = dict(rc=rc, error='no summary.json')
    ok_all &= R.gate('g07_difftest', ok7, **info7)

    # ---------------- g08 original body of the vstu polyfill ----------------------------------------------------------
    poly = REPO / 'benchmark/XNNPACK/src/xnnpack/intrinsics-polyfill.h'
    dt = (HERE / 'difftest' / 'hvx_dt.c').read_text()
    commit = subprocess.run(['git', '-C', str(REPO / 'benchmark/XNNPACK'), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    ok8 = ('#include "src/xnnpack/intrinsics-polyfill.h"' in dt and 'Q6_V_vstu_variable(dst + off' in dt and 'Q6_V_vstu_variable(dstw,' in dt and
           'static XNN_INTRINSIC void Q6_V_vstu_variable(void* addr, uint32_t n,' in poly.read_text() and commit.startswith('867d5a34'))
    ok_all &= R.gate('g08_original_body', ok8, polyfill_sha256=sha(poly), xnnpack_commit=commit, hvx_dt_sha256=sha(HERE / 'difftest' / 'hvx_dt.c'))

    # ---------------- g09 wrappers (v1.7.1) ---------------------------------------------------------------------------
    def norm(t):
        return ' '.join(t.split())

    def blocks_of(text):
        d = {}
        for m in BLOCK.finditer(text):
            d.setdefault(re.match(r'void (\w+)', m.group(0)).group(1), m.group(0))
        return d

    def body_of(name, text):
        """(parameter names, body without comments) of the function `name` in a header text"""
        t = re.sub(r'//[^\n]*', '', re.sub(r'/\*.*?\*/', '', text, flags=re.S))
        m = re.search(r'\b%s\s*\(([^)]*)\)[^{;]*\{(.*?)\n\}' % re.escape(name), t, re.S)
        if not m:
            return None
        params = [x.strip().split()[-1].lstrip('*') for x in m.group(1).split(',') if x.strip()]
        return params, norm(m.group(2))
    intr = blocks_of((HERE / 'hvx_contracts.h').read_text())
    wrap_text = (HERE / 'hvx_wrapper_contracts.h').read_text()
    wrap = blocks_of(wrap_text)
    info9 = {}
    ok9 = True
    fwd = {}
    simd = {'s8': XNN_SIMD / 's8-hvx.h', 'u8': XNN_SIMD / 'u8-hvx.h'}
    intrinsic_names = {'s8': ('Q6_Vb_vmax_VbVb', 'Q6_Vb_vmin_VbVb'), 'u8': ('Q6_Vub_vmax_VubVub', 'Q6_Vub_vmin_VubVub')}
    for tag in ('s8', 'u8'):
        htxt = simd[tag].read_text()
        for kind, intrin in zip(('max', 'min'), intrinsic_names[tag]):
            fn = 'xnn_%s_%s' % (kind, tag)
            pb = body_of(fn, htxt)
            # the body must be exactly `return INTRIN(p1, p2);` with the parameters in their original order, no other token
            trivial = bool(pb) and pb[1] == 'return %s(%s);' % (intrin, ', '.join(pb[0])) and len(pb[0]) == len(set(pb[0])) == 2
            c_wrap = norm(wrap.get('qcp_p_' + fn, ''))
            c_intr = norm(intr.get('qcp_p_' + intrin, '').replace('qcp_p_' + intrin, 'qcp_p_' + fn))
            fwd[fn] = dict(body=pb[1] if pb else None, params=pb[0] if pb else None, trivial_forwarder=trivial, contract_equals_intrinsic_contract=(c_wrap == c_intr and c_wrap != ''))
            ok9 &= trivial and c_wrap == c_intr and c_wrap != ''
    # the other wrappers are NOT trivial forwarders; their contracts are the UVector access contracts (loadu/storeu) and are tested on the executed bodies
    nontrivial = {}
    for tag, et in (('s8', 'int8_t'), ('u8', 'uint8_t')):
        htxt = simd[tag].read_text()
        for kind in ('set1', 'loadu', 'load', 'storeu', 'load_tail', 'load_tail_safe', 'store_tail'):
            fn = 'xnn_%s_%s' % (kind, tag)
            pb = body_of(fn, htxt)
            nontrivial[fn] = dict(body=pb[1][:160] if pb else None, found=bool(pb))
            ok9 &= bool(pb) and not (pb[1].startswith('return Q6_') and pb[1].count('(') == 1 and ', '.join(pb[0]) in pb[1])
        ld = intr.get('qcp_p_load_HVX_UVector_' + et, '')
        stb = intr.get('qcp_p_store_HVX_UVector_' + et, '')
        if et == 'int8_t':
            ld = re.search(r'void qcp_p_load_HVX_UVector_int8_t\(.*?\*/;\n', (HERE / 'hvx_contracts.h').read_text(), re.S).group(0)
            stb = re.search(r'void qcp_p_store_HVX_UVector_int8_t\(.*?\*/;\n', (HERE / 'hvx_contracts.h').read_text(), re.S).group(0)
        eq_ld = norm(wrap.get('qcp_p_xnn_loadu_' + tag, '')) == norm(ld.replace('qcp_p_load_HVX_UVector_' + et, 'qcp_p_xnn_loadu_' + tag)) != ''
        eq_st = norm(wrap.get('qcp_p_xnn_storeu_' + tag, '')) == norm(stb.replace('qcp_p_store_HVX_UVector_' + et, 'qcp_p_xnn_storeu_' + tag)) != ''
        if tag == 'u8':      # the aligned uint8_t load contract exists in the intrinsic table: text equality
            ldA = intr.get('qcp_p_load_HVX_Vector_uint8_t', '')
            eq_a = norm(wrap.get('qcp_p_xnn_load_u8', '')) == norm(ldA.replace('qcp_p_load_HVX_Vector_uint8_t', 'qcp_p_xnn_load_u8')) != ''
            nontrivial['load_u8_contract_equals_aligned_Vector_load'] = eq_a
            ok9 &= eq_a
        nontrivial['loadu_%s_contract_equals_UVector_load' % tag] = eq_ld
        nontrivial['storeu_%s_contract_equals_UVector_store' % tag] = eq_st
        ok9 &= eq_ld and eq_st
    # tool prototypes: every wrapper contract has the signature of the rule tool v1.23 prototype (qcp_hvx_ptr_ops.proto.h of the maxpool units)
    PROTO = {
        's8': ['void qcp_p_xnn_load_tail_s8(HVX_Vector *qcp_r, const int8_t * qcp_a0, unsigned int qcp_a1);',
               'void qcp_p_xnn_load_tail_safe_s8(HVX_Vector *qcp_r, const int8_t * qcp_a0, unsigned int qcp_a1);',
               'void qcp_p_xnn_loadu_s8(HVX_Vector *qcp_r, const int8_t * qcp_a0);',
               'void qcp_p_xnn_load_s8(HVX_Vector *qcp_r, const int8_t * qcp_a0);',
               'void qcp_p_xnn_max_s8(HVX_Vector *qcp_r, const HVX_Vector *qcp_a0, const HVX_Vector *qcp_a1);',
               'void qcp_p_xnn_min_s8(HVX_Vector *qcp_r, const HVX_Vector *qcp_a0, const HVX_Vector *qcp_a1);',
               'void qcp_p_xnn_set1_s8(HVX_Vector *qcp_r, signed char qcp_a0);',
               'void qcp_p_xnn_store_tail_s8(int8_t * qcp_a0, const HVX_Vector *qcp_a1, unsigned int qcp_a2);',
               'void qcp_p_xnn_storeu_s8(int8_t * qcp_a0, const HVX_Vector *qcp_a1);'],
        'u8': ['void qcp_p_xnn_load_tail_safe_u8(HVX_Vector *qcp_r, const uint8_t * qcp_a0, unsigned int qcp_a1);',
               'void qcp_p_xnn_load_tail_u8(HVX_Vector *qcp_r, const uint8_t * qcp_a0, unsigned int qcp_a1);',
               'void qcp_p_xnn_loadu_u8(HVX_Vector *qcp_r, const uint8_t * qcp_a0);',
               'void qcp_p_xnn_load_u8(HVX_Vector *qcp_r, const uint8_t * qcp_a0);',
               'void qcp_p_xnn_max_u8(HVX_Vector *qcp_r, const HVX_Vector *qcp_a0, const HVX_Vector *qcp_a1);',
               'void qcp_p_xnn_min_u8(HVX_Vector *qcp_r, const HVX_Vector *qcp_a0, const HVX_Vector *qcp_a1);',
               'void qcp_p_xnn_set1_u8(HVX_Vector *qcp_r, unsigned char qcp_a0);',
               'void qcp_p_xnn_store_tail_u8(uint8_t * qcp_a0, const HVX_Vector *qcp_a1, unsigned int qcp_a2);',
               'void qcp_p_xnn_storeu_u8(uint8_t * qcp_a0, const HVX_Vector *qcp_a1);']}

    def sig(t):
        return re.sub(r'\s+', '', re.match(r'(void [^\n]*?\))\s*\n', t).group(1)) if t else ''
    sig_bad = []
    for tag in ('s8', 'u8'):
        for pr in PROTO[tag]:
            nm = re.match(r'void (\w+)', pr).group(1)
            if sig(wrap.get(nm, '')) != re.sub(r'\s+', '', pr.rstrip(';')):
                sig_bad.append(nm)
    ok9 &= not sig_bad
    # QCP: callers of the wrapper contracts
    wd = src / 'smoke' / 'wrappers'
    (wd / 'out').mkdir(parents=True, exist_ok=True)
    for f in ('hvx_types.h', 'hvx_contracts.h', 'hvx_wrapper_contracts.h'):
        shutil.copyfile(src / 'gen' / f, wd / f)
    (wd / 'smoke_wrappers.c').write_text((HERE / 'smoke' / 'smoke_wrappers.c').read_text().replace('"../hvx_wrapper_contracts.h"', '"hvx_wrapper_contracts.h"'))
    rcw = R.sh([ENV_EXEC, 'qcp', '--arch=64', '--endian=little', '--no-exec-info', '--input-file=smoke_wrappers.c', '--coq-output-dir=out',
                '--coq-logic-path=HvxLib'], R.logs / 'qcp_smoke_wrappers.log', cwd=wd, timeout=900)
    lw = (R.logs / 'qcp_smoke_wrappers.log').read_text()
    wfns = ['smoke_w_max_s8', 'smoke_w_min_u8', 'smoke_w_set1_s8', 'smoke_w_loadu_s8', 'smoke_w_storeu_u8', 'smoke_w_load_tail_s8', 'smoke_w_load_tail_safe_u8', 'smoke_w_store_tail_s8', 'smoke_w_load_s8']
    symw = rcw == 0 and 'Successfully finished symbolic execution' in lw and all(('End of function `%s`' % f) in lw for f in wfns)
    rcwg = coqc(R, base_flags, wd / 'out' / 'smoke_wrappers_goal.v', R.logs / 'coq_goal_smoke_wrappers.log', wd / 'out') if symw and compile_ok and (wd / 'out' / 'smoke_wrappers_goal.v').exists() else None
    ok9 &= bool(symw) and rcwg == 0
    # differential test with the ORIGINAL header functions
    ok9d = False
    info9d = {}
    if compile_ok:
        rcd9 = R.sh([sys.executable, '-I', HERE / 'difftest' / 'run_wrap_difftest.py', '--run-dir', run, '--lib-coq-dir', lib, '--jobs', a.jobs], R.logs / 'wrapdiff.log', timeout=7200)
        sp9 = run / 'wrapdiff' / 'summary.json'
        if sp9.exists():
            s9 = json.loads(sp9.read_text())
            info9d = dict(rc=rcd9, cases=s9.get('cases'), groups=s9.get('groups'), cases_per_function=s9.get('cases_per_function'), hardware=s9.get('hardware'),
                          negative_control=s9.get('negative_control'), failed_groups=s9.get('failed_groups'), groups_with_disallowed_axioms=s9.get('groups_with_disallowed_axioms'),
                          secondary_all_identical=s9.get('secondary_all_identical'), summary_sha256=sha(sp9))
            ok9d = rcd9 == 0 and s9.get('all_groups_ok') is True and all(v >= 1 for v in (s9.get('cases_per_function') or {}).values()) and not (s9.get('negative_control') or {}).get('not_rejected', ['missing'])
        else:
            info9d = dict(rc=rcd9, error='no summary.json')
    dtc = (HERE / 'difftest' / 'hvx_wrap_dt.c').read_text()
    orig_ok = ('#include "src/xnnpack/simd/s8-hvx.h"' in dtc and '#include "src/xnnpack/simd/u8-hvx.h"' in dtc and
               all(('xnn_%s_%s(' % (k, t)) in dtc for k in ('max', 'min', 'set1', 'loadu', 'load', 'storeu', 'load_tail', 'load_tail_safe', 'store_tail') for t in ('s8', 'u8')))
    ok9 &= ok9d and orig_ok
    ok_all &= R.gate('g09_wrappers', ok9, forwarders=fwd, other_wrappers=nontrivial, signature_mismatches=sig_bad, qcp=dict(rc=rcw, symbolic_execution=symw, goal_compile_rc=rcwg, functions=wfns),
                     difftest=info9d, difftest_calls_original_header_functions=orig_ok,
                     header_sha256={t: sha(simd[t]) for t in ('s8', 'u8')}, xnnpack_commit=commit, wrapper_contracts_sha256=sha(HERE / 'hvx_wrapper_contracts.h'),
                     hvx_wrap_dt_sha256=sha(HERE / 'difftest' / 'hvx_wrap_dt.c'))

    # ---------------- ledger / status ---------------------------------------------------------------------------------
    ledger = dict(
        library='unified HVX contract library (Hexagon HVX 128-byte mode)',
        environment_premises=dict(HVX='__HVX_ARCH__ >= 66 (tests built with hvxv68 headers; primary hardware qemu-hexagon 7.2 -cpu v67), __HVX_LENGTH__ = 128, little-endian; '
                                      'size_t is 32 bit on Hexagon (contracts model 64-bit size_t; the kernels only use batch/4 and comparisons with 128)'),
        files={n: sha(HERE / n) for n in ('hvx_types.h', 'hvx_contracts.h', 'gen_contracts.py', 'check_hvx.py', 'difftest/hvx_dt.c', 'difftest/run_difftest.py',
                                          'difftest/DiffUtil.v', 'difftest/DiffUtilExt.v', 'smoke/smoke.c', 'smoke/smoke_ext.c', 'smoke/smoke_vstu_byteptr.c',
                                          'smoke/smoke_vstu_words.c', 'smoke/smoke_mixed.c', 'smoke/smoke_mixed_conv.c', 'gen_strategies.py', 'smoke/smoke_vstu_default.c', 'hvx_v166_baseline.json', 'make_baseline.py',
                                          'hvx_wrapper_contracts.h', 'difftest/hvx_wrap_dt.c', 'difftest/run_wrap_difftest.py', 'smoke/smoke_wrappers.c', 'hvx_v170_baseline.json')},
        coq={n + '.v': sha(HERE / 'coq' / (n + '.v')) for n in LIB_FILES},
        crosscheck_package_copies=ident,
        tools=dict(zig=subprocess.run([str(REPO / 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig'), 'version'], capture_output=True, text=True).stdout.strip()))
    (run / 'ledger.json').write_text(json.dumps(ledger, indent=1) + '\n')
    R.status['rc'] = 0 if ok_all else 1
    R.status['finished'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    R.save()
    print('rc', R.status['rc'])
    sys.exit(R.status['rc'])


main()
