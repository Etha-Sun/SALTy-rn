#!/usr/bin/env python3
"""proof/check.py -- the one entry point of the x24 transposec package (SSSE3 4x4 source versus RVV vlx1 target at VLEN 128 / 256 / 512).

usage: python3 proof/check.py --run-dir <EMPTY dir> [--jobs 32] [--stages g1,g2,...]
Gates (all stages run by default; --stages is for development only and then the result is NOT a pass):
  g1 identity     sources are byte-identical to the pinned XNNPACK checkout and to ledger.json; frozen target and shim tree match the ledger
  g2 lowering     the rule tool pinned in proof/tool (sha256 from ledger) regenerates proof/lowered.  x86: flow A on the real XNN_ALIGN shim (x24/shim) with
                  --local-aligned-sidefile (R64b: unit-ssse3.alignments.json); rvv: tool on the frozen target; files byte-equal, version strings aside
  g3 pins         intrinsic library / tool / Coq library copies match the ledger
  g4 libs         Coq libraries compile from scratch
  g5 units        annotated units regenerate (only comments added), QCP symbolic execution of 4 units (x86 + RVV x3) and the strategy file
  g6 proofs       every VC of the 4 units is proved (generated Lemmas, Qed), VC_Correct modules, Print Assumptions only whitelisted axioms
  g7 equivalence  the three equivalent() units (QCP + Qed proofs)
  g8 contracts    contract text of each kernel in the proved unit == equivalence-unit declaration == committed proof/bridge text (whitespace normalised)
  g9 b1           scan_goal.py over every generated goal file: no VC with duplicate-address left-hand side
  g10 witness     non-emptiness witness of equivalent() (statement generated from the QCP goal)
  g11 closure     every callee of a proved kernel is a proved body or a pinned library contract; the proved bodies carry only the tool-output tokens
  g12 difftests   library drivers (x86 native, RVV under QEMU), the original unaligned_* helper bodies, and the two ORIGINAL kernels against each other
The run writes <run-dir>/status.json (full command line, gate results).
Environment: XT_LIBS overrides the pinned library directory (development only; such a run is recorded and is never a pass)."""
import argparse
import json
import os
import re
import shutil
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / 'x24'))
sys.path.insert(0, str(Path(__file__).resolve().parent / 'x24/difftest'))
from common import (GATES, GateError, PKG, REPO, REPO_TOOL, TOOL, XNNPACK, LIBS, QCPENV, gate, norm_ws, require, run, sha_file, tree_sha)  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument('--run-dir', required=True)
ap.add_argument('--jobs', type=int, default=32)
ap.add_argument('--stages', default='')
ap.add_argument('--dev-reuse', action='store_true', help='development only: reuse an existing run dir (no setup); the result is then never a pass')
args = ap.parse_args()
RUN = Path(args.run_dir).resolve()
T_START = time.time()
CMDLINE = ' '.join(sys.argv)
ALL = ['g1', 'g2', 'g3', 'g4', 'g5', 'g6', 'g7', 'g8', 'g9', 'g10', 'g11', 'g12']
STAGES = args.stages.split(',') if args.stages else ALL
if '--update' in CMDLINE:
    raise SystemExit('no --update* switches in a formal run')
LEDGER = json.loads((PKG / 'ledger.json').read_text())
XSRC = 'x24-transposec-4x4-ssse3.c'
RSRC = 'x24-transposec-vl-rvv.c'
X86_ENTRY = 'xnn_x24_transposec_ukernel__4x4_ssse3'
RVV_ENTRY = 'xnn_x24_transposec_ukernel__vlx1_rvv'
VLENS = ['128', '256', '512']
ALLOW = [l.split('#')[0].strip() for l in (PKG / 'proof/assumptions-allowlist.txt').read_text().splitlines()]
ALLOW = {a for a in ALLOW if a}
FLAGS_X86 = ['--isa', 'x86', '--preprocessed', '--trust-intrinsic-vocabulary', '--do-while-normalise', '--local-aligned-sidefile', '--entry', X86_ENTRY]   # R17b + R64b (tool v1.23.9)
DEV_LIBS = 'XT_LIBS' in os.environ
DEV_SKIP = [u for u in os.environ.get('XT_DEV_SKIP', '').split(',') if u]   # development only: units left out of g11 (the run is then never a pass)
AD = 'x24/dev/ssse3'
RD = 'x24/dev/rvv24'
ED = 'x24/eq'
XG_ORDER = ['XtI64Mask', 'XtAvx', 'XtAvxCol', 'XtAvxMask', 'XtAvxChain', 'XtAvxStore', 'XtAvxBits', 'XtAvxAuto', 'XtRvvLaneG', 'XtStripG', 'XtU8', 'XtVsseg3', 'XtVsseg3Auto']
XG8_ORDER = ['XtX8Net', 'XtX8Fp', 'XtX8Auto', 'XtX8Cut', 'XtX8Cl', 'XtX8To', 'XtX8Eq']
XG24_ORDER = ['XtX24Defs', 'XtX24Net', 'XtX24Col', 'XtX24Chain', 'XtX24Cut', 'XtX24Geo', 'XtX24Aux', 'XtX24Geo2', 'XtX24Eq']
U1 = 'u1'   # stem of the x86 unit
LOCAL_ALIGNED = '[VEKTO-M-local-aligned]'   # user-signed (11-20): arrays declared XNN_ALIGN(N) / aligned(N) are N-byte aligned; one qcp_assume_aligned(&arr[0], N) per sidefile record


def setup():
    if args.dev_reuse:
        return
    if RUN.exists() and any(RUN.iterdir()):
        raise SystemExit('run dir must be empty: ' + str(RUN))
    RUN.mkdir(parents=True, exist_ok=True)
    for d in ('scratch', 'proof', 'logs'):
        (RUN / d).mkdir(parents=True, exist_ok=True)
    skip = shutil.ignore_patterns('*.vo', '*.vos', '*.vok', '*.glob', '*.aux', 'Dbg*', '__pycache__')
    for f in (PKG / 'scratch').iterdir():
        shutil.copy(f, RUN / 'scratch' / f.name)
    shutil.copytree(PKG / 'x24', RUN / 'x24', ignore=skip)
    shutil.copy(PKG / 'proof/units/unit-ssse3.c', RUN / AD / 'unit-ssse3.c')
    if 'g2' not in STAGES:   # development: the stored rule-tool outputs stand in for the g2 regeneration
        for src, dst in ((PKG / 'proof/lowered/x86', RUN / AD / 'lowered'), (PKG / 'proof/lowered/rvv', RUN / RD / 'lowered')):
            shutil.copytree(src, dst, dirs_exist_ok=True)
    shutil.copytree(PKG / 'proof/coq', RUN / 'proof/coq', ignore=skip)
    shutil.copytree(PKG / 'impl', RUN / 'impl')
    shutil.copy(PKG / 'proof/assumptions-allowlist.txt', RUN / 'proof/assumptions-allowlist.txt')


def g1():
    bad = []
    for key, info in LEDGER['sources'].items():
        p = PKG / info['path']
        if sha_file(p) != info['sha256']:
            bad.append('source %s differs from ledger' % key)
        if info.get('xnnpack_path'):
            q = XNNPACK / info['xnnpack_path']
            if not q.is_file() or sha_file(q) != info['sha256']:
                bad.append('source %s differs from XNNPACK' % key)
    for key, info in LEDGER['targets'].items():
        if sha_file(PKG / info['path']) != info['sha256']:
            bad.append('target %s differs from ledger' % key)
    for key, info in LEDGER['trees'].items():
        if tree_sha(PKG / info['path']) != info['tree_sha256']:
            bad.append('tree %s differs from ledger' % key)
    head = run(['git', '-C', XNNPACK, 'rev-parse', 'HEAD'], check=False)[1].strip()
    if not head.startswith(LEDGER['xnnpack_commit']):
        bad.append('XNNPACK checkout is %s, ledger says %s' % (head[:8], LEDGER['xnnpack_commit']))
    extra = sorted(set(p.name for p in (PKG / 'impl').iterdir() if p.is_file()) - set(Path(i['path']).name for i in list(LEDGER['sources'].values()) + list(LEDGER['targets'].values())))
    require(not bad and not extra, '; '.join(bad) + ('; unexpected files in impl/: %s' % extra if extra else ''))
    gate('g1 identity', 'PASS', '%d sources, %d targets, %d trees match the ledger' % (len(LEDGER['sources']), len(LEDGER['targets']), len(LEDGER['trees'])))


def _verstrip(text):
    return re.sub(r'rvv_ptr_lower \d+\.\d+\.\d+', 'rvv_ptr_lower VERSION', text)


def g2():
    tv = LEDGER['tool']
    require(sha_file(TOOL / 'rvv_ptr_lower.py') == tv['rvv_ptr_lower_py_sha256'], 'rvv_ptr_lower.py (proof/tool) sha256 differs from the ledger')
    require(('TOOL_VERSION = "rvv_ptr_lower %s"' % tv['version']) in (TOOL / 'rvv_ptr_lower.py').read_text(), 'proof/tool is not the ledger version')
    require(sha_file(TOOL / 'config.json') == tv['config_json_sha256'], 'config.json sha256 differs from the ledger')
    repo_now = (REPO_TOOL / 'rvv_ptr_lower.py').exists() and sha_file(REPO_TOOL / 'rvv_ptr_lower.py') == tv['rvv_ptr_lower_py_sha256']
    ad, rd = RUN / AD, RUN / RD
    out_x = ad / 'lowered'
    out_r = rd / 'lowered'
    run(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', RUN / 'x24/shim/include-x86', '-I', RUN / 'impl', 'unit-ssse3.c', '-o', 'unit-ssse3.i'], cwd=ad, log=RUN / 'logs/g2_gcc_e.log')
    run(['python3', '-I', TOOL / 'rvv_ptr_lower.py'] + FLAGS_X86 + ['--out-dir', out_x, 'unit-ssse3.i'], cwd=ad, log=RUN / 'logs/g2_tool_x86.log')
    run(['python3', '-I', TOOL / 'rvv_ptr_lower.py', '--isa', 'rvv', '--out-dir', out_r, RUN / 'impl' / RSRC], cwd=RUN, log=RUN / 'logs/g2_tool_rvv.log')
    n = 0
    for fresh, stored in ((out_x, PKG / 'proof/lowered/x86'), (out_r, PKG / 'proof/lowered/rvv')):
        names = sorted(p.name for p in stored.iterdir())
        require(names == sorted(p.name for p in fresh.iterdir()), 'tool output file set differs: %s' % fresh)
        for nm in names:
            a, b = (stored / nm).read_text(), (fresh / nm).read_text()
            require(_verstrip(a) == _verstrip(b), 'lowered output differs (modulo the tool version string in the header comment): %s/%s' % (stored.name, nm))
            n += 1
    gate('g2 lowering', 'PASS', '%d files regenerated by the rule tool %s pinned in proof/tool (repository tool currently %s) (flags x86: %s; alignment records: %s)' % (
        n, tv['version'], 'identical' if repo_now else 'a different version', ' '.join(FLAGS_X86), _records()))


def g3():
    require(LIBS.is_dir(), 'the pinned intrinsic library directory does not exist yet: %s (library v1.7.3 is not published)' % LIBS)
    bad = []
    if sha_file(LIBS / 'SHA256SUMS') != LEDGER['library']['SHA256SUMS_sha256']:
        bad.append('intrinsic library SHA256SUMS differs from the ledger (%s)' % LIBS)
    for rel, h in LEDGER['library']['files'].items():
        if sha_file(LIBS / rel) != h:
            bad.append('library file %s' % rel)
    for rel, h in LEDGER['coq_copies'].items():
        if sha_file(PKG / 'proof/coq' / rel) != h:
            bad.append('Coq copy %s differs from the ledger' % rel)
    for rel, src in LEDGER['coq_copy_sources'].items():
        if sha_file(PKG / 'proof/coq' / rel) != sha_file(LIBS / src):
            bad.append('Coq copy %s differs from the library file %s' % (rel, src))
    for rel, h in LEDGER['scripts'].items():
        if sha_file(PKG / rel) != h:
            bad.append('script %s differs from the ledger' % rel)
    for rel, h in LEDGER['xtlibg'].items():
        if sha_file(PKG / 'x24/coq/XtLibG' / rel) != h:
            bad.append('XtLibG file %s differs from the ledger' % rel)
    for rel, h in LEDGER['xtlibg8'].items():
        if sha_file(PKG / 'x24/coq/XtLibG8' / rel) != h:
            bad.append('XtLibG8 file %s differs from the ledger' % rel)
    for rel, h in LEDGER['xtlibg24'].items():
        if sha_file(PKG / 'x24/coq/XtLibG24' / rel) != h:
            bad.append('XtLibG24 file %s differs from the ledger' % rel)
    require(not DEV_LIBS, 'XT_LIBS is set: development library, not the pinned one')
    require(not bad, '; '.join(bad))
    gate('g3 pins', 'PASS', 'library %s..., %d library files, %d Coq copies, %d XtLibG + %d XtLibG8 + %d XtLibG24 files, %d scripts match' % (
        LEDGER['library']['SHA256SUMS_sha256'][:8], len(LEDGER['library']['files']), len(LEDGER['coq_copies']), len(LEDGER['xtlibg']), len(LEDGER['xtlibg8']), len(LEDGER['xtlibg24']),
        len(LEDGER['scripts'])))


COQ_ORDER = ['VektoRvv/RvvModel.v', 'X86Lib/X86Base.v', 'X86Lib/X86Lib.v', 'X86Lib/X86Range.v', 'CommonLib/CommonLib.v', 'CommonLib/FloorModel.v', 'CommonLib/CommonLibV170.v',
             'XtLib/XtBaseE.v', 'XtLib/XtDefs.v', 'XtLib/XtLemmas.v', 'XtLib/XtPhase.v', 'XtLib/XtRvvLane.v', 'XtLib/XtStrip.v', 'XtLib/XtStrip2.v', 'XtLib/XtMemE.v',
             'XtLib/XtMemB.v', 'XtLib/XtOuter.v', 'XtLib/XtRvvStride.v', 'XtLib/XtRvvMin.v', 'XtLib/XtRvvAlt.v', 'XtLib/XtRvvUl.v', 'XtLib/XtRvvAuto.v', 'XtLib/XtRvvAuto2.v',
             'XtLib/XtRvvAuto3.v', 'VektoSpec/Observation.v',
             'XtLib/XtX86.v', 'XtLib/XtX86Prof.v', 'XtLib/XtX86Net.v', 'XtLib/XtX86Col.v', 'XtLib/XtX86Col2.v', 'XtLib/XtX86Col3.v', 'XtLib/XtX86Col4.v', 'XtLib/XtX86Col5.v',
             'XtLib/XtX86Chain.v', 'XtLib/XtX86Chain2.v', 'XtLib/XtX86Bits.v', 'XtLib/XtX86Rd.v', 'XtLib/XtX86Aux.v', 'XtLib/XtX86Aux2.v', 'XtLib/XtEq.v']


def g4():
    for v in VLENS:
        run(['python3', RUN / 'x24/gen_profile8.py', v, RUN / ('x24/coq/XtLibG/XtRvvProfile8_%s.v' % v)], cwd=RUN, log=RUN / ('logs/g4_profile%s.log' % v))
    def fresh(base, f):   # development only (--dev-reuse): skip a file whose .vo is newer than the source; XT_DEV_BUDGET (s) stops starting new compiles
        vo = (RUN / base / f).with_suffix('.vo')
        if args.dev_reuse and vo.exists() and vo.stat().st_mtime > (RUN / base / f).stat().st_mtime:
            return True
        if args.dev_reuse and os.environ.get('XT_DEV_BUDGET') and time.time() - T_START > float(os.environ['XT_DEV_BUDGET']):
            raise GateError('development time budget used up (rerun with --dev-reuse to continue)')
        return False
    for f in COQ_ORDER:
        if not fresh('proof/coq', f):
            run(['bash', RUN / 'scratch/cq.sh', f], cwd=RUN, log=RUN / 'logs' / ('g4_' + f.replace('/', '_') + '.log'))
    gfiles = ['XtLibG/%s.v' % m for m in XG_ORDER] + ['XtLibG/XtRvvProfile8_%s.v' % v for v in VLENS] + ['XtLibG8/%s.v' % m for m in XG8_ORDER] + ['XtLibG24/%s.v' % m for m in XG24_ORDER]
    for f in gfiles:
        if not fresh('x24/coq', f):
            run(['bash', RUN / 'x24/cqp24.sh', f], cwd=RUN, log=RUN / 'logs' / ('g4_' + f.replace('/', '_') + '.log'))
    on_disk = {str(p.relative_to(PKG / 'proof/coq')) for p in (PKG / 'proof/coq').rglob('*.v')}
    unused = sorted(on_disk - set(COQ_ORDER))
    on_disk_g = ({'XtLibG/' + p.name for p in (PKG / 'x24/coq/XtLibG').glob('*.v')} | {'XtLibG8/' + p.name for p in (PKG / 'x24/coq/XtLibG8').glob('*.v')}
                 | {'XtLibG24/' + p.name for p in (PKG / 'x24/coq/XtLibG24').glob('*.v')})
    unused_g = sorted(on_disk_g - set(gfiles))
    gate('g4 libs', 'PASS', '%d + %d Coq files compiled from scratch%s%s' % (len(COQ_ORDER), len(gfiles), '; not compiled (unused): %s' % unused if unused else '',
                                                                             '; XtLibG not compiled: %s' % unused_g if unused_g else ''))


def _contract(src, name):
    ms = list(re.finditer(r'(void %s\(([^)]*)\))\s*(?:XNN_OOB_READS)?\s*(/\*@ With.*?\*/)' % name, src, re.S))
    require(ms, 'no contract for ' + name)
    m = ms[-1]
    return norm_ws(m.group(1)), norm_ws(m.group(3))


def _done(path, marker=None):
    """development only (--dev-reuse): an existing result of an earlier partial run is reused; the XT_DEV_BUDGET (s) stops starting new long steps"""
    if not args.dev_reuse:
        return False
    p = Path(path)
    if p.exists() and (marker is None or marker in p.read_text()):
        return True
    if os.environ.get('XT_DEV_BUDGET') and time.time() - T_START > float(os.environ['XT_DEV_BUDGET']):
        raise GateError('development time budget used up (rerun with --dev-reuse to continue)')
    return False


def g5():
    ad, rd = RUN / AD, RUN / RD
    ad_env = dict(os.environ, XT_LIB=str(LIBS))
    ok_msg = 'Successfully finished symbolic execution'
    if not _done(ad / (U1 + '.c')):
        run(['python3', 'gen_unit24.py', U1 + '.c'], cwd=ad, log=RUN / 'logs/g5_gen_x86.log', env=ad_env)
    if not _done(ad / ('qcp_%s.log' % U1), ok_msg):
        run(['bash', 'run_qcp.sh', U1, '3000', '5'], cwd=ad, log=RUN / 'logs/g5_qcp_x86.log', timeout=7200)
    require(ok_msg in (ad / ('qcp_%s.log' % U1)).read_text(), 'QCP symbolic execution of the SSSE3 unit failed')
    from concurrent.futures import ThreadPoolExecutor

    def one(v):
        log = rd / ('qcp%s.log' % v)
        if not _done(log, ok_msg):
            run(['bash', 'run_qcp.sh', v, '900', '5'], cwd=rd, log=RUN / ('logs/g5_qcp_rvv%s.log' % v), check=False, timeout=7200, env=dict(os.environ, XT_LIB=str(LIBS)))
        return v, ok_msg in (log.read_text() if log.exists() else '')
    with ThreadPoolExecutor(3) as ex:
        res = list(ex.map(one, VLENS))
    require(all(ok for _, ok in res), 'QCP symbolic execution failed: %s' % res)
    # strategy file (StrategyCheck + the reviewed proof file) and the goal file of the SSSE3 unit
    if not _done(ad / ('gen_%s/%s_exp_goal.vo' % (U1, U1))):
        run(['python3', 'build_goal.py', U1], cwd=ad, log=RUN / 'logs/g5_goal_x86.log', timeout=7200)
    for v in VLENS:
        if not _done(rd / ('gen' + v) / ('u%s_exp_goal.vo' % v)):
            run(['bash', RUN / 'x24/cqg24.sh', rd / ('gen' + v), 'XtRvv24_' + v, 'u%s_exp_goal.v' % v, '1800'], cwd=RUN, log=RUN / ('logs/g5_goal_rvv%s.log' % v))
    n = {v: len(re.findall(r'^Axiom proof_of_', (rd / ('gen' + v) / ('u%s_exp_goal.v' % v)).read_text(), re.M)) for v in VLENS}
    nx = len(re.findall(r'^Axiom proof_of_', (ad / ('gen_%s/%s_exp_goal.v' % (U1, U1))).read_text(), re.M))
    gate('g5 units', 'PASS', 'QCP symbolic execution of 4 units; VC axioms: x86 %d, rvv %s; strategy file checked' % (nx, n))


def _assumptions(text, expect):
    blocks = len(re.findall(r'^Axioms:|^Closed under the global context', text, re.M))
    names = set(re.findall(r'^\s*([\w\.\']+) :', text, re.M))
    extra = sorted(n for n in names if n not in ALLOW and not any(a.endswith('.' + n) for a in ALLOW))
    forbidden = any('addr_of_arrow_field_inv' in n for n in names)
    return blocks == expect and not extra and not forbidden, blocks, extra, forbidden


def g6():
    ad, rd = RUN / AD, RUN / RD
    if not _done(ad / ('final_%s.log' % U1), 'Closed under the global context'):
        run(['python3', 'gen_proofs24s.py', U1, '--jobs', str(args.jobs), '--chunks', str(2 * args.jobs), '--tmo', '7200'], cwd=ad, log=RUN / 'logs/g6_proofs_x86.log', timeout=28800)
    text = (ad / ('final_%s.log' % U1)).read_text()
    nx = len(re.findall(r'^Axiom proof_of_', (ad / ('gen_%s/%s_exp_goal.v' % (U1, U1))).read_text(), re.M))
    ok, blocks, extra, forb = _assumptions(text, nx)
    require(ok, 'x86 assumptions: blocks %d (expected %d), extra %s, forbidden %s' % (blocks, nx, extra, forb))
    detail = ['x86: %d VCs' % nx]
    for v in VLENS:
        if not _done(rd / ('final%s.log' % v), 'Axioms:'):
            run(['python3', RUN / 'x24/gen_proofs24.py', v, '--jobs', str(args.jobs)], cwd=RUN, log=RUN / ('logs/g6_proofs_rvv%s.log' % v), timeout=14400)
        t = (rd / ('final%s.log' % v)).read_text()
        n = len(re.findall(r'^Axiom proof_of_', (rd / ('gen' + v) / ('u%s_exp_goal.v' % v)).read_text(), re.M))
        ok, blocks, extra, forb = _assumptions(t, n)
        require(ok, 'rvv%s assumptions: blocks %d (expected %d), extra %s, forbidden %s' % (v, blocks, n, extra, forb))
        detail.append('rvv%s: %d VCs' % (v, n))
    for p in list((ad / ('gen_' + U1)).glob('pfx_*.v')) + [q for v in VLENS for q in (rd / ('gen' + v)).glob('pf_*.v')]:
        require(not re.search(r'\bAdmitted\b|\bAxiom\b|\bParameter\b', p.read_text()), 'Admitted/Axiom in ' + p.name)
    gate('g6 proofs', 'PASS', '; '.join(detail) + '; only whitelisted axioms, no Admitted/Axiom/Parameter in the proof files')


def g7():
    for v in VLENS:
        rc, out = run(['python3', RUN / ED / 'build_eq24.py', v], cwd=RUN, log=RUN / ('logs/g7_eq%s.log' % v), timeout=7200)
        require('qcp rc 0 True' in out and 'goal rc 0' in out and 'prove rc 0' in out and 'final rc 0' in out, 'equivalence unit %s failed: %s' % (v, out[-400:]))
    gate('g7 equivalence', 'PASS', 'equivalent() for VLEN %s proved (QCP + Qed)' % '/'.join(VLENS))


def g8():
    ad, rd, ed = RUN / AD, RUN / RD, RUN / ED
    sx, cx = _contract((ad / (U1 + '.c')).read_text(), X86_ENTRY)
    n = 0
    bridge = json.loads((PKG / 'proof/bridge/contracts.json').read_text())
    require(bridge['x86']['signature'] == sx and bridge['x86']['contract'] == cx, 'committed bridge contract of the x86 kernel differs from the proved unit')
    spec = norm_ws((PKG / 'spec.c').read_text())
    require(spec == norm_ws((ed / 'spec.c').read_text()), 'spec.c differs from the equivalence-unit source')
    for v in VLENS:
        sr, cr = _contract((rd / ('u%s.c' % v)).read_text(), RVV_ENTRY)
        eq = (ed / ('eq%s.c' % v)).read_text()
        require(_contract(eq, X86_ENTRY) == (sx, cx), 'x86 declaration in eq%s.c differs from the proved contract' % v)
        require(_contract(eq, RVV_ENTRY) == (sr, cr), 'rvv declaration in eq%s.c differs from the proved contract' % v)
        require(bridge['rvv' + v]['signature'] == sr and bridge['rvv' + v]['contract'] == cr, 'committed bridge contract rvv%s differs from the proved unit' % v)
        n += 3
    require(X86_ENTRY + '(input, output_a' in spec and RVV_ENTRY + '(input, output_b' in spec, 'spec.c does not call the two kernels')
    gate('g8 contracts', 'PASS', '%d contract comparisons (proved unit == equivalence declaration == committed bridge, whitespace normalised)' % n)


def g9():
    scan = RUN / 'proof/x24/scan_goal.py'
    if not scan.exists():
        scan = PKG / 'proof/x24/scan_goal.py'
    goals = [RUN / AD / ('gen_%s/%s_exp_goal.v' % (U1, U1))] + [RUN / RD / ('gen' + v) / ('u%s_exp_goal.v' % v) for v in VLENS] + [RUN / ED / ('gen' + v) / ('eq%s_goal.v' % v) for v in VLENS]
    rc, out = run(['python3', scan] + goals, log=RUN / 'logs/g9_scan_goal.log')
    m = re.search(r'TOTAL: (\d+) VCs, (\d+) LHS atoms examined, (\d+) VCs with duplicate-address LHS', out)
    require(m and m.group(3) == '0', 'B1 scan: ' + (m.group(0) if m else out[-300:]))
    gate('g9 b1', 'PASS', m.group(0))


QFLAGS = None


def coqc(f, flags, cwd, log, timeout=3600):
    """one coqc under timeout / prlimit with the QCP flags; returns (rc, output)"""
    global QFLAGS
    if QFLAGS is None:
        QFLAGS = json.loads(Path('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
    return run(['prlimit', '--as=34359738368', 'timeout', str(timeout), QCPENV, 'coqc'] + QFLAGS + flags + [f], cwd=cwd, log=log, check=False, timeout=timeout + 60)


def g10():
    """non-emptiness: the Require of equivalent() (generated from the QCP goal of the equivalence unit, per VLEN) is satisfied by a concrete state"""
    import witness
    nonempty = (PKG / 'proof/witness/NonEmpty.v').read_text()
    d = RUN / 'witness'
    d.mkdir(exist_ok=True)
    detail = []
    for v in VLENS:
        gd = RUN / ED / ('gen' + v)
        goal = (gd / ('eq%s_goal.v' % v)).read_text()
        try:
            text, stmt, n = witness.witness_text(goal, nonempty)
        except ValueError as e:
            raise GateError('witness: %s' % e)
        require(n == int(v) // 8, 'vsl_ok of the Require has N = %d, expected %d for VLEN %s' % (n, int(v) // 8, v))
        shutil.copy(gd / ('eq%s_goal.v' % v), d / ('eq%s_goal.v' % v))
        (d / ('Witness%s.v' % v)).write_text(text)
        (d / ('statement%s.v' % v)).write_text(stmt)
        rc, out = run(['bash', RUN / 'x24/cqe24.sh', d, 'XtEq24_' + v, 'eq%s_goal.v' % v, '1800'], cwd=RUN, log=RUN / ('logs/g10_goal%s.log' % v), check=False, timeout=1900)
        require(rc == 0, 'goal file for the witness does not compile (VLEN %s):\n%s' % (v, out[-800:]))
        rc, out = run(['bash', RUN / 'x24/cqe24.sh', d, 'XtEq24_' + v, 'Witness%s.v' % v, '3600'], cwd=RUN, log=RUN / ('logs/g10_witness%s.log' % v), check=False, timeout=3700)
        require(rc == 0, 'witness VLEN %s does not compile:\n%s' % (v, out[-1500:]))
        ok, blocks, extra, forb = _assumptions(out, 1)
        require(ok, 'witness VLEN %s assumptions: blocks %d, extra %s, forbidden %s' % (v, blocks, extra, forb))
        detail.append('VLEN %s: N=%d, input [16,68) output_a [68,116) output_b [116,164), block 4x4, strides 12' % (v, n))
    gate('g10 witness', 'PASS', 'Require of equivalent() is satisfiable at every VLEN (statement generated from the QCP goal): ' + '; '.join(detail))


def _impl_alignments():
    """the XNN_ALIGN(N) declarations of the ORIGINAL source: (array, N), in source order"""
    src = (PKG / 'impl' / XSRC).read_text()
    return [(m.group(2), int(m.group(1))) for m in re.finditer(r'XNN_ALIGN\((\d+)\)\s+static\s+const\s+\w+\s+(\w+)\s*\[', src)]


def _expected_alignments():
    """the records of the rule tool's alignments side file (regenerated in g2), which must coincide with the XNN_ALIGN declarations of impl/"""
    side = json.loads((RUN / AD / 'lowered/unit-ssse3.alignments.json').read_text())['alignments']
    recs = [(r['variable'], int(r['alignment'])) for r in side if r['function'] == X86_ENTRY]
    require(len(recs) == len(side) and recs, 'alignment records of other functions or none')
    require(recs == _impl_alignments(), 'side-file records %s differ from the alignment records %s' % (recs, _impl_alignments()))
    return recs


def _records():
    return ', '.join('%s:%d' % r for r in _expected_alignments())


def _strip_assume_aligned(toks, name):
    """remove the qcp_assume_aligned(&arr[0], N); statements of [VEKTO-M-local-aligned]; they must be exactly one per XNN_ALIGN declaration of impl/ (arrays and N in source order)"""
    exp = _expected_alignments()
    require(exp, 'no alignment records')
    out, found, i = [], [], 0
    while i < len(toks):
        if toks[i] == 'qcp_assume_aligned':
            require(i + 9 < len(toks) and toks[i + 1] == '(' and toks[i + 2] == '&' and toks[i + 4:i + 7] == ['[', '0', ']'] and toks[i + 7] == ','
                    and toks[i + 8].isdigit() and toks[i + 9] == ')' and toks[i + 10] == ';', 'unexpected qcp_assume_aligned call shape in the %s unit' % name)
            found.append((toks[i + 3], int(toks[i + 8])))
            i += 11
            continue
        out.append(toks[i])
        i += 1
    require(sorted(found) == sorted(exp) and len(found) == len(exp), '%s: qcp_assume_aligned calls %s differ from the alignment records %s' % (name, found, exp))
    return out


def g11():
    """call closure (every callee reachable from a proved kernel is either a proved body or a library contract) and annotation-only check"""
    import callclosure as CC
    lib = LIBS
    ad, rd = RUN / AD, RUN / RD
    cfgs = [('x86', ad / (U1 + '_exp.c'), ad / ('gen_%s/%s_exp_goal.v' % (U1, U1)), X86_ENTRY, ['x86/x86_contracts.h', 'common/common_contracts.h'],
             PKG / 'proof/lowered/x86/unit-ssse3.normalized.c', ad / (U1 + '.c'))]
    for v in VLENS:
        cfgs.append(('rvv' + v, rd / ('u%s_exp.c' % v), rd / ('gen' + v) / ('u%s_exp_goal.v' % v), RVV_ENTRY,
                     ['rvv/rvv_contracts_vlen%s.h' % v, 'rvv/rvv_e2_aliases.h'], PKG / 'proof/lowered/rvv/x24-transposec-vl-rvv.lowered.c', rd / ('u%s.c' % v)))
    report, detail = {}, []
    for name, unit, goal, entry, libs, lowered, annotated in cfgs:
        if name in DEV_SKIP:
            continue
        texts = [(lib / f).read_text() for f in libs] + ([LEDGER['local_aligned']['contract_decl']] if name == 'x86' else [])
        errs, rep = CC.check(unit.read_text(), texts, entry, goal.read_text())
        require(not errs, 'call closure %s: %s' % (name, '; '.join(errs)))
        # negative control: a library whose contract of one used intrinsic is changed must be rejected
        victim = next(f for f in rep['library_contracts'] if f.startswith(('qcpo__mm', 'qcp_p_vlsseg', 'qcp_p_vse')))
        pat = re.compile(re.escape(victim) + r'\s*\([^;{}]*?\)\s*(?:XNN_OOB_READS\s*)?(/\*@.*?\*/)', re.S)
        mutated = [pat.sub(lambda m: m.group(0).replace(m.group(1), m.group(1).replace('Require', 'Require 0 == 0 &&', 1)), t) for t in texts]
        require(mutated != texts, 'negative control: cannot locate the contract text of ' + victim)
        errs2, _ = CC.check(unit.read_text(), mutated, entry, goal.read_text())
        require(errs2, 'negative control: a changed library contract of %s was not detected' % victim)
        # annotation-only: the verified function bodies carry exactly the tokens of the rule-tool output (or of the XNNPACK header for the helpers)
        ann = {n: [dd for dd in v if dd['body']] for n, v in CC.parse_items(annotated.read_text()).items()}
        low = {n: [dd for dd in v if dd['body']] for n, v in CC.parse_items(lowered.read_text()).items()}
        xmath = {n: [dd for dd in v if dd['body']] for n, v in CC.parse_items((XNNPACK / 'src/xnnpack/math.h').read_text()).items()}
        compared = []
        for fn in [entry] + rep['proved_bodies']:
            a = ann.get(fn)
            ref = low.get(fn) or (xmath.get(fn) if fn != entry else None)
            require(a and ref, 'annotation check %s: no reference body for %s' % (name, fn))
            atok = CC.tokens(a[0]['body'])
            if name == 'x86' and fn == entry:
                atok = _strip_assume_aligned(atok, name)
            require(atok == CC.tokens(ref[0]['body']), 'annotation check %s: the verified body of %s differs from the rule-tool output / XNNPACK header' % (name, fn))
            compared.append(fn)
        report[name] = rep
        detail.append('%s: proved bodies %s, library contracts %d, bodies = tool output%s: %s' % (name, rep['proved_bodies'], len(rep['library_contracts']),
                                                                                        ' (+ %d qcp_assume_aligned calls of ' % len(_expected_alignments()) + LOCAL_ALIGNED + ', one per side-file record = XNN_ALIGN declaration of impl/)' if name == 'x86' else '', compared))
    (RUN / 'closure.json').write_text(json.dumps(report, indent=1))
    gate('g11 closure', 'PASS', ' | '.join(detail))


def _data_tokens(rep_names, unit_contracts, data_text):
    """every named Coq function in the Ensure of a used library contract must occur in the regenerated difftest data"""
    missing = []
    for n in rep_names:
        c = unit_contracts.get(n, '')
        c = c.split('Ensure', 1)[1] if 'Ensure' in c else c   # the lanes / bytes the instruction produces; the Require side only states address footprints
        toks = sorted(set(re.findall(r'\b(?:x86|le|rv|rvv)_\w+', c)))
        for t in toks:
            if t not in data_text:
                missing.append((n, t))
    return missing


def g12():
    """differential tests, all re-run here: the library's drivers on real instructions (x86 native, RVV under QEMU at VLEN 128/256/512), the original
    unaligned_store_* bodies, and the two ORIGINAL kernels against each other (and the original inequivalence at block_width = 0)"""
    import libws
    import run_kernels
    import callclosure as CC
    from concurrent.futures import ThreadPoolExecutor
    ws = RUN / 'libws'
    if not (args.dev_reuse and ws.exists()):
        libws.assemble(LIBS, ws)
    pc = RUN / 'proof/coq'
    results = {}
    xd = ws / 'x86ws/lib/x86/difftest'
    dr = RUN / 'difftest/x86reg'
    rc, out = run(['python3', xd / 'gen.py', dr, '--n', '150'], cwd=xd, log=RUN / 'logs/g12_x86reg_gen.log', timeout=3600)
    summ = json.loads((dr / 'diff_summary.json').read_text())
    require(all(v['det_inconsistent'] == 0 for v in summ.values()), 'x86 register harness: deterministic ops disagree between builds')
    base_flags = ['-R', str(pc / 'X86Lib'), 'X86Lib', '-Q', str(dr), 'X86Lib']
    shutil.copy(xd / 'DiffBase.v', dr / 'DiffBase.v')
    rc, o = coqc('DiffBase.v', base_flags, dr, RUN / 'logs/g12_x86reg_DiffBase.log')
    require(rc == 0, 'DiffBase.v does not compile: ' + o[-800:])
    regfiles = sorted(p.name for p in dr.glob('DiffReg_*.v'))
    with ThreadPoolExecutor(args.jobs) as ex:
        res = list(ex.map(lambda f: (f, coqc(f, base_flags, dr, RUN / ('logs/g12_x86reg_%s.log' % f))[0]), regfiles))
    require(regfiles and all(rc == 0 for _, rc in res), 'x86 register data files failing: %s' % [f for f, rc in res if rc])
    results['x86_reg'] = {'ops': len(summ), 'cases': sum(v['cases'] for v in summ.values()), 'coq_files': len(regfiles)}
    dm = RUN / 'difftest/x86mem'
    xm = xd / 'gen_mem.py'
    rc, out = run(['python3', xm, dm], cwd=xd, log=RUN / 'logs/g12_x86mem_gen.log', timeout=3600)
    require('frame violations: []' in out and 'build disagreements: []' in out, 'x86 memory harness: ' + out[-300:])
    shutil.copy(xd / 'DiffBase.v', dm / 'DiffBase.v')
    mflags = ['-R', str(pc / 'X86Lib'), 'X86Lib', '-Q', str(dm), 'X86Lib']
    rc, o = coqc('DiffBase.v', mflags, dm, RUN / 'logs/g12_x86mem_DiffBase.log')
    require(rc == 0, 'DiffBase.v (mem) does not compile: ' + o[-800:])
    rc, o = coqc('DiffMem_0.v', mflags, dm, RUN / 'logs/g12_x86mem_DiffMem_0.log')
    require(rc == 0, 'DiffMem_0.v does not compile: ' + o[-800:])
    results['x86_mem'] = {'summary': out.strip().splitlines()[-1][:200]}
    rvvws = ws / 'rvvws'
    dt = RUN / 'difftest/rvv'
    dt.mkdir(parents=True, exist_ok=args.dev_reuse)
    run(['bash', rvvws / 'lib/rvv/difftest/build_dt.sh', dt], log=RUN / 'logs/g12_rvv_build.log', timeout=3600)
    for v in VLENS:
        rc, out = run(['python3', '-I', rvvws / 'lib/rvv/difftest/run_dt.py', '--vlen', v, '--run-dir', dt / ('r' + v), '--binary', dt / 'rvv_dt', '--jobs', str(args.jobs)],
                      log=RUN / ('logs/g12_rvv_%s.log' % v), check=False, timeout=7200)
        sj = dt / ('r' + v) / 'summary.json'
        require(sj.exists(), 'RVV difftest VLEN %s produced no summary: %s' % (v, out[-500:]))
        s = json.loads(sj.read_text())
        require(rc == 0 and not s.get('errors') and not s.get('coq_failures'), 'RVV difftest VLEN %s failed: %s' % (v, {k: s.get(k) for k in ('errors', 'coq_failures')}))
        results['rvv' + v] = {k: s.get(k) for k in ('cases', 'ops', 'coq_files', 'coq_failures', 'qemu72_equals_qemu1113', 'tail_policy_diffs')}
    cl = json.loads((RUN / 'closure.json').read_text())
    dc = RUN / 'difftest/common'
    if any(n for n in cl.get('x86', {}).get('library_contracts', []) if n.startswith('unaligned_')):
        rc, out = run(['python3', ws / 'x86ws/lib/common/gen_common.py', dc, XNNPACK], cwd=ws / 'x86ws/lib/common', log=RUN / 'logs/g12_common_gen.log', timeout=3600)
        cflags = ['-R', str(pc / 'CommonLib'), 'CommonLib', '-Q', str(dc), 'CommonLib']
        rc, o = coqc('DiffCommon.v', cflags, dc, RUN / 'logs/g12_common_DiffCommon.log')
        require(rc == 0, 'DiffCommon.v does not compile: ' + o[-800:])
        results['common'] = {'summary': out.strip().splitlines()[-1][:200] if out.strip() else ''}
    x86data = ''.join(p.read_text() for p in list(dr.glob('Diff*.v')) + list(dm.glob('Diff*.v')) + (list(dc.glob('Diff*.v')) if dc.exists() else []))
    miss = []
    for name, rep in cl.items():
        if name == 'x86':
            lib_items = {}
            for f in ('x86/x86_contracts.h', 'common/common_contracts.h'):
                for n, dd in CC.parse_items((LIBS / f).read_text()).items():
                    lib_items.setdefault(n, []).extend(dd)
            data = x86data
        else:
            v = name[3:]
            lib_items = {}
            for f in ('rvv/rvv_contracts_vlen%s.h' % v, 'rvv/rvv_e2_aliases.h'):
                for n, dd in CC.parse_items((LIBS / f).read_text()).items():
                    lib_items.setdefault(n, []).extend(dd)
            data = ''.join(p.read_text() for p in (dt / ('r' + v) / 'coq').glob('Dt*.v'))
        contracts = {n: next((dd['contract'] for dd in lib_items.get(n, []) if dd['contract']), '') for n in rep['library_contracts']}
        miss += [(name,) + m for m in _data_tokens(rep['library_contracts'], contracts, data)]
    require(not miss, 'named Coq functions of used contracts without differential data: %s' % miss[:10])
    results['coverage'] = 'every named Coq function of the used library contracts occurs in the regenerated data (%s units)' % ', '.join(cl)
    kr = run_kernels.build_and_run(PKG, RUN / 'difftest/kernels')
    summary, errors = run_kernels.check(kr)
    require(not errors, 'kernel difftest: ' + '; '.join(errors))
    exp = LEDGER.get('difftest_expected', {})
    require(exp, 'ledger.json has no difftest_expected')
    require(summary['domain_cases'] == exp['domain_cases'] and summary['domain_digest'] == exp['domain_digest'], 'kernel difftest result differs from the ledger: %s' % summary)
    results['kernels'] = summary
    results['qemu_sigsegv_retries'] = kr.get('qemu_sigsegv_retries', [])
    (RUN / 'difftest/results.json').write_text(json.dumps(results, indent=1, default=str))
    gate('g12 difftests', 'PASS', json.dumps(results, default=str)[:1800])


def main():
    t0 = time.time()
    status = {'command': CMDLINE, 'run_dir': str(RUN), 'stages': STAGES, 'started': time.strftime('%Y-%m-%d %H:%M:%S'), 'xt_libs_override': os.environ.get('XT_LIBS')}
    rc = 0
    try:
        setup()
        for s in ALL:
            if s in STAGES:
                globals()[s]()
    except GateError as e:
        gate('error', 'FAIL', str(e)[:2000])
        rc = 1
    status['gates'] = GATES
    status['complete'] = STAGES == ALL
    status['pass'] = (not args.dev_reuse) and (not DEV_LIBS) and (not DEV_SKIP) and rc == 0 and STAGES == ALL and all(g['status'] == 'PASS' for g in GATES)
    status['seconds'] = round(time.time() - t0)
    (RUN / 'status.json').write_text(json.dumps(status, indent=1))
    pend = [g['gate'] for g in GATES if g['status'] == 'PENDING']
    print('RESULT:', 'PASS' if status['pass'] else 'NOT A PASS' + (' (pending: %s)' % ', '.join(pend) if pend else ''), '(%d s)' % status['seconds'])
    sys.exit(0 if status['pass'] else 1)


main()
