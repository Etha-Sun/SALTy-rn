"""QCP-level gates of the RVV side of the f32-vsigmoid package (called from proof/check.py).

Stages (every stage works in the fresh run directory; nothing is reused from an earlier run):
  T  rule tool (tools/rvv_ptr_lower) re-run on impl/<rvv>.c; version and sha256 of the tool are recorded and compared
     with the ledger; output must equal proof/lowered/rvv/*.lowered.c byte for byte
  C  call closure of the lowered kernel: every callee is an intrinsic contract of contracts/rvv/decls.h.in
     (contract-only, one shared library for all VLENs, sha256 in the ledger)
  U  per VLEN (128/256/512): annotated unit (gen_units.py) -> cpp -> QCP; goal file sha256 == ledger
  S  strategy file -> StrategyCheck; goal sha256 == ledger
  K  Coq: lane library, strategy proofs, per-VLEN model + goal + one proof per witness (parallel), Final.v
     (`Module Checked : VC_Correct`) and `Print Assumptions` of every field against the allowlist
"""
import concurrent.futures as cf
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

KERNEL = 'xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v'
VLENS = (128, 256, 512)
LANES_ORDER = ['LaneBase', 'AvxLanes', 'RvvLanes', 'RvvLists', 'SigmoidLanes', 'SigmSpec', 'Consts', 'Chain', 'ArrayFacts', 'Vsetvl']
TOOL_DIR = Path(__file__).resolve().parents[2] / 'tools' / 'rvv_ptr_lower'   # vendored copy, sha256-pinned by check.py (ledger vendored_tool)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def parse_assumptions(stdout, allow, nblocks):
    """-> (axioms seen, not-allowlisted axioms, blocks seen)."""
    seen = set()
    closed = stdout.count('Closed under the global context')
    for line in stdout.splitlines():
        m = re.match(r'^(\S+)\s*:', line)
        if m and not line.startswith('Axioms'):
            seen.add(m.group(1))
    blocks = stdout.count('Axioms:') + closed
    assert blocks == nblocks, 'Print Assumptions blocks %d != %d' % (blocks, nblocks)
    return sorted(seen), sorted(seen - allow)


def load_allow(path):
    allow = set()
    for line in open(path):
        line = line.split('#')[0].strip()
        if line:
            allow.add(line.split()[0])
    return allow


class Stage:
    def __init__(self, pkg, ledger, run, jobs, gate, env, flags, notes):
        self.pkg, self.ledger, self.run, self.jobs = Path(pkg), ledger, Path(run), jobs
        self.gate, self.env, self.flags, self.notes = gate, env, flags, notes
        self.q = ledger['qcp_stage']
        self.timings = {}
        self.cpu_times = {}

    # ------------------------------------------------------------------ helpers
    def sh(self, cmd, cwd, log, timeout):
        # CPU time of THIS child (and the descendants it waited for) via wait4: RUSAGE_CHILDREN is process-wide and would
        # also count other stages running concurrently in check.py.
        t = time.monotonic()
        with open(log, 'w') as f:
            p = subprocess.Popen([str(c) for c in cmd], cwd=cwd, stdout=f, stderr=subprocess.STDOUT)
            while True:
                pid, status, ru = os.wait4(p.pid, os.WNOHANG)
                if pid:
                    break
                if time.monotonic() - t > timeout:
                    p.kill()
                    os.wait4(p.pid, 0)
                    raise subprocess.TimeoutExpired(cmd, timeout)
                time.sleep(0.2)
            p.returncode = os.waitstatus_to_exitcode(status)
        self.timings[Path(log).name] = round(time.monotonic() - t, 1)
        self.cpu_times[Path(log).name] = ru.ru_utime + ru.ru_stime
        return p.returncode

    def coqc(self, qflags, filename, cwd, log, timeout=1800):
        return self.sh([self.env] + self.flags + qflags + [filename], cwd, log, timeout)

    # ------------------------------------------------------------------ stages
    def tool(self):
        out = self.run / 'tool-rvv'
        out.mkdir(parents=True)
        src = self.pkg / self.q['rvv_source']
        rc = self.sh(['python3', '-I', TOOL_DIR / 'rvv_ptr_lower.py', '--isa', 'rvv', '--out-dir', out, src], out, self.run / 'tool-rvv.log', 600)
        self.gate('T rule tool rc=0 on the original RVV kernel', rc == 0, open(self.run / 'tool-rvv.log').read()[-300:])
        meta = json.load(open(out / (src.stem + '.lowering.json')))
        self.gate('T tool version == ledger (%s)' % meta['tool'], meta['tool'] == self.q['tool']['version'], meta['tool'])
        self.gate('T tool sha256 (rvv_ptr_lower.py, config.json) == ledger',
                  sha(TOOL_DIR / 'rvv_ptr_lower.py') == self.q['tool']['sha256_py'] and sha(TOOL_DIR / 'config.json') == self.q['tool']['sha256_config'])
        self.gate('T tool rejections == 0', not meta['rejections'], str(meta['rejections'])[:200])
        fresh = (out / (src.stem + '.lowered.c')).read_bytes()
        stored = (self.pkg / self.q['lowered_rvv']).read_bytes()
        self.gate('T tool output == proof/lowered/rvv (byte-identical)', fresh == stored)
        self.lowered = out / (src.stem + '.lowered.c')
        return out

    def closure(self):
        text = self.lowered.read_text()
        body = text[text.index('void ' + KERNEL + '('):]
        called = set(re.findall(r'\b((?:qcp_|__riscv_)\w+)\s*\(', body))
        decls = (self.pkg / 'contracts/rvv/decls.h.in').read_text()
        declared = set(re.findall(r'^\w[\w\s\*]*?\b((?:qcp_|__riscv_)\w+)\s*\(', decls, re.M))
        missing = sorted(called - declared)
        self.gate('C call closure: every callee of the lowered kernel is a contract of contracts/rvv/decls.h.in (%d callees)' % len(called), not missing, str(missing))
        # contract-only: the library has no function bodies
        self.gate('C contract library has no function bodies', not re.search(r'\)\s*\{', re.sub(r'/\*@.*?\*/', '', decls, flags=re.S)))
        self.callees = sorted(called)

    def units(self):
        sys.path.insert(0, str(self.pkg / 'proof/lib'))
        import gen_units
        self.notes.append('QCP has no exponent syntax: scientific-notation float literals of the tool output are written in positional decimal by gen_units.py (exact Decimal arithmetic, checked); no other change to the tool output.')
        slp = ['-slp', str(self.pkg / 'proof/c/VsigRvv'), 'VsigRvv']
        for v in VLENS:
            u = self.run / ('unit%d' % v)
            gen_units.generate(v, str(u), str(self.lowered), pkg=str(self.pkg))
            rc = self.sh(['gcc', '-E', '-P', '-CC', '-nostdinc', u / 'kernel.c', '-o', u / 'kernel_flat.c'], u, u / 'cpp.log', 60)
            assert rc == 0, 'cpp failed for VLEN %d' % v
            (u / 'flat').mkdir()
            shutil.copyfile(u / 'kernel_flat.c', u / 'flat' / 'kernel.c')
            (u / 'qcp').mkdir()
            rc = self.sh([self.env, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                          '--input-file=' + str(u / 'flat/kernel.c'), '--coq-output-dir=' + str(u / 'qcp'),
                          '--coq-logic-path=VsigRvv%d' % v] + slp, u, u / 'qcp.log', 900)
            self.gate('U VLEN %d: QCP rc=0' % v, rc == 0, open(u / 'qcp.log').read()[-300:])
            g = sha(u / 'qcp/kernel_goal.v')
            self.gate('U VLEN %d: QCP goal sha256 == ledger' % v, g == self.q['goal_sha256'][str(v)], g)
        sd = self.run / 'strategy'
        sd.mkdir()
        src = self.pkg / 'proof/c/VsigRvv/vsig_array.strategies'
        rc = self.sh([self.env, 'StrategyCheck', '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(src), '--coq-output-dir=' + str(sd), '--coq-logic-path=VsigRvv'], sd, self.run / 'strategy.log', 300)
        self.gate('S StrategyCheck rc=0', rc == 0, open(self.run / 'strategy.log').read()[-300:])
        g = sha(sd / 'vsig_array_strategy_goal.v')
        self.gate('S strategy goal sha256 == ledger', g == self.q['strategy_goal_sha256'], g)

    def forbidden(self, paths):
        bad = []
        for p in paths:
            t = re.sub(r'\(\*.*?\*\)', '', Path(p).read_text(), flags=re.S)
            for m in re.finditer(r'^\s*(Admitted|Axiom|Parameter|Hypothesis|Conjecture|Variable)\b|\badmit\b|\bAbort\b', t, re.M):
                bad.append((str(p), m.group(0).strip()))
        return bad

    def compile_all(self):
        from_pkg = self.pkg / 'proof'
        coq = self.run / 'coq'
        lanes = coq / 'SigLanes'
        lanes.mkdir(parents=True)
        for f in LANES_ORDER:
            shutil.copyfile(from_pkg / 'bridge/Lanes' / (f + '.v'), lanes / (f + '.v'))
        sdir = coq / 'VsigRvv'
        sdir.mkdir()
        shutil.copyfile(self.run / 'strategy/vsig_array_strategy_goal.v', sdir / 'vsig_array_strategy_goal.v')
        shutil.copyfile(from_pkg / 'coq/VsigRvv/vsig_array_strategy_proof.v', sdir / 'vsig_array_strategy_proof.v')
        shutil.copyfile(from_pkg / 'coq/VsigRvv/vsig_array_strategy_final.v', sdir / 'vsig_array_strategy_final.v')
        qs = ['-Q', str(lanes), 'SigLanes', '-Q', str(sdir), 'VsigRvv']
        for v in VLENS:
            d = coq / ('VsigRvv%d' % v)
            d.mkdir()
            qs += ['-Q', str(d), 'VsigRvv%d' % v]
            (d / 'Model.v').write_text((from_pkg / 'coq/VsigRvv/Model.v.in').read_text().replace('@N@', str(v // 16)))
            shutil.copyfile(self.run / ('unit%d' % v) / 'qcp/kernel_goal.v', d / 'kernel_goal.v')
        self.qs = qs
        logs = self.run / 'logs'
        logs.mkdir()
        ok = []

        def job(label, d, f, timeout=7200):
            rc = self.coqc(qs, f, d, logs / (label + '.log'), timeout)
            ok.append((label, rc))
            print('coq', label, rc, self.timings.get(label + '.log'), flush=True)
            return rc

        # lane library: a chain
        for f in LANES_ORDER:
            rc = job('lane-' + f, lanes, f + '.v')
            self.gate('K coqc SigLanes/%s.v' % f, rc == 0, open(logs / ('lane-' + f + '.log')).read()[-600:])
            if rc:
                return False
        pre = []
        with cf.ThreadPoolExecutor(self.jobs) as ex:
            futs = {ex.submit(job, 'strat-goal', sdir, 'vsig_array_strategy_goal.v'): 'strat-goal'}
            for v in VLENS:
                futs[ex.submit(job, 'model%d' % v, coq / ('VsigRvv%d' % v), 'Model.v')] = 'model%d' % v
            for f in cf.as_completed(futs):
                pre.append((futs[f], f.result()))
        self.gate('K coqc strategy goal + 3 models', all(rc == 0 for _, rc in pre), str(pre))
        rc = job('strat-proof', sdir, 'vsig_array_strategy_proof.v')
        self.gate('K coqc strategy proofs', rc == 0, open(logs / 'strat-proof.log').read()[-600:])
        rc = job('strat-final', sdir, 'vsig_array_strategy_final.v')
        self.gate('K strategy Final (Module Checked : Strategy_Correct)', rc == 0, open(logs / 'strat-final.log').read()[-600:])
        # kernel goals (big, parallel) then proofs
        with cf.ThreadPoolExecutor(self.jobs) as ex:
            gs = {v: ex.submit(job, 'goal%d' % v, coq / ('VsigRvv%d' % v), 'kernel_goal.v') for v in VLENS}
            res = {v: f.result() for v, f in gs.items()}
        self.gate('K coqc 3 kernel goal files', all(rc == 0 for rc in res.values()), str(res))
        if any(res.values()):
            return False
        sys.path.insert(0, str(self.pkg / 'proof/lib'))
        import genbody
        chunk_jobs = []
        for v in VLENS:
            d = coq / ('VsigRvv%d' % v)
            argv = sys.argv
            sys.argv = ['genbody', str(d / 'kernel_goal.v'), KERNEL, 'VsigRvv%d' % v, str(d), '6']
            genbody.main()
            sys.argv = argv
            bad = self.forbidden(sorted(d.glob('c*.v')))
            self.gate('K VLEN %d: generated proof scripts contain no Admitted/Axiom/admit' % v, not bad, str(bad[:3]))
            for c in sorted(d.glob('c*.v')):
                chunk_jobs.append((v, d, c.name))
        results = []
        with cf.ThreadPoolExecutor(self.jobs) as ex:
            futs = {ex.submit(job, 'v%d-%s' % (v, f[:-2]), d, f, 7200): (v, f) for v, d, f in chunk_jobs}
            for f in cf.as_completed(futs):
                results.append((futs[f], f.result()))
        failed = [(k, rc) for k, rc in results if rc]
        self.gate('K coqc %d proof chunks (3 VLENs x %d witnesses)' % (len(results), self.q['witnesses']), not failed, str(failed[:5]))
        if failed:
            return False
        allow = load_allow(self.pkg / 'proof/assumptions-allowlist.txt')
        finals = {}
        with cf.ThreadPoolExecutor(self.jobs) as ex:
            fs = {v: ex.submit(job, 'final%d' % v, coq / ('VsigRvv%d' % v), 'Final.v', 7200) for v in VLENS}
            finals = {v: f.result() for v, f in fs.items()}
        self.gate('K Final.v: Module Checked : VC_Correct typechecks (3 VLENs)', all(rc == 0 for rc in finals.values()), str(finals))
        if any(finals.values()):
            return False
        for v in VLENS:
            out = open(logs / ('final%d.log' % v)).read()
            seen, extra = parse_assumptions(out, allow, self.q['witnesses'] + self.q['strategies'])
            self.gate('K VLEN %d: Print Assumptions of %d VCs + %d strategy lemmas only allowlisted axioms (%d distinct)' % (v, self.q['witnesses'], self.q['strategies'], len(seen)), not extra, str(extra))
        # strategy assumptions
        out = open(logs / 'strat-final.log').read()
        seen, extra = parse_assumptions(out, allow, self.q['strategies'])
        self.gate('K strategies: Print Assumptions of %d strategy proofs only allowlisted axioms' % self.q['strategies'], not extra, str(extra))
        return True

    def execute(self):
        self.run.mkdir(parents=True, exist_ok=True)
        assert not any(self.run.iterdir()), 'run directory must be empty'
        self.tool()
        self.closure()
        self.units()
        ok = self.compile_all()
        self.notes.append('qcp stage timings (s): ' + json.dumps(self.timings))
        return ok
