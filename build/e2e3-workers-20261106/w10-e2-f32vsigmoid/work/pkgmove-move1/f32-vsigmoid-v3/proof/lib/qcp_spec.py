"""QCP-level gates of the comparator (proof/c/VsigCmp) and of spec.c (called from proof/check.py).

Comparator: gcc -E -> QCP -> StrategyCheck -> Coq (Observation, ListBridge, CmpLogic, strategy goal/proof, goal, per-VC
proofs in comparator_checked.v, Print Assumptions of every field against the allowlist).
spec.c: contracts/spec_frontend.h.in + proof/bridge/bridge.c + spec.c -> gcc -E -> QCP (callee contracts of bridge.c)
-> Coq (spec_checked.v; reuses the lane library and the RVV strategy proofs compiled by the RVV stage of the same run)
-> Print Assumptions of every field.
Contract consistency gate (callee_contracts, run inside the spec stage): for each of the three callees (AVX kernel, RVV kernel,
compare_outputs) the function name + signature + /*@ ... */ contract that QCP read when the body was proved (the flat files of the
rvv unit128/256/512, the x86 unit, the comparator) must equal, token for token (only whitespace may differ), both the declaration
in proof/bridge/bridge.c and the declaration in the flat spec.c that QCP read for the spec proof.
"""
import re
import shutil
import sys
from pathlib import Path

import qcp_rvv
from qcp_rvv import sha, parse_assumptions, load_allow


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


def contract_tokens(text, fname):
    """Tokens of `<ret> fname(<params>) /*@ ... */`; None unless there is exactly one such definition or declaration."""
    ms = list(re.finditer(r'(?m)^[ \t]*(?:void|int)[ \t]+' + re.escape(fname) + r'\s*\(', text))
    if len(ms) != 1:
        return None
    i = ms[0].start()
    j = text.find('/*@', i)
    if j < 0 or re.search(r'[{;]', text[i:j]):
        return None
    k = text.index('*/', j) + 2
    return re.findall(r'\w+|\S', text[i:k])


class SpecStage(qcp_rvv.Stage):
    def __init__(self, pkg, ledger, run, jobs, gate, env, flags, notes):
        super().__init__(pkg, ledger, run, jobs, gate, env, flags, notes)
        self.cx = ledger['qcp_stage_cmp']
        self.sx = ledger['qcp_stage_spec']

    def fields(self, goal_text, module='VC_Correct'):
        i = goal_text.index('Module Type ' + module)
        return re.findall(r'^\s*Axiom (proof_of_\S+) : (\S+)\.', goal_text[i:], re.M)

    CALLEES = [('xnn_f32_vsigmoid_ukernel__avx_rr2_p5_div_u16', 'x86', 'unit/flat/unit.c'),
               ('xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v', 'rvv', 'unit128/flat/kernel.c'),
               ('xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v', 'rvv', 'unit256/flat/kernel.c'),
               ('xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v', 'rvv', 'unit512/flat/kernel.c'),
               ('compare_outputs', 'cmp', 'flat/comparator.c')]

    def callee_contracts(self, spec_flat):
        rd = self.run.parent
        bridge = (self.pkg / 'proof/bridge/bridge.c').read_text()
        sflat = Path(spec_flat).read_text()
        for fname, stage, rel in self.CALLEES:
            proved_path = rd / stage / rel
            proved = contract_tokens(proved_path.read_text(), fname) if proved_path.exists() else None
            br = contract_tokens(bridge, fname)
            sp = contract_tokens(sflat, fname)
            self.gate('B contract of %s as proved (%s/%s) found exactly once' % (fname, stage, rel), bool(proved))
            self.gate('B contract of %s: proved (%s/%s) == proof/bridge/bridge.c (name, signature, annotation; whitespace only normalised)' % (fname, stage, rel),
                      bool(proved) and proved == br)
            self.gate('B contract of %s: proved (%s/%s) == the declaration QCP read in spec.c (flat)' % (fname, stage, rel),
                      bool(proved) and proved == sp)

    # ------------------------------------------------------------------ comparator
    def comparator(self):
        self.run.mkdir(parents=True, exist_ok=True)
        assert not any(self.run.iterdir()), 'run directory must be empty'
        P = self.pkg / 'proof/c/VsigCmp'
        run = self.run
        q, flat, sq = run / 'q', run / 'flat', run / 'sq'
        for d in (q, flat, sq):
            d.mkdir()
        rc = self.sh(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I' + str(P), P / 'comparator.c', '-o', flat / 'comparator.c'], run, run / 'cpp.log', 60)
        assert rc == 0, 'cpp failed on comparator.c'
        rc = self.sh([self.env, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                      '--input-file=' + str(flat / 'comparator.c'), '--coq-output-dir=' + str(q), '--coq-logic-path=VsigCmp',
                      '-slp', str(P), 'VsigCmp'], run, run / 'qcp.log', 900)
        self.gate('CMP QCP rc=0 on comparator.c', rc == 0, open(run / 'qcp.log').read()[-300:])
        if rc:
            return False
        g = sha(q / 'comparator_goal.v')
        self.gate('CMP QCP goal sha256 == ledger', g == self.cx['goal_sha256'], g)
        rc = self.sh([self.env, 'StrategyCheck', '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(P / 'cmp.strategies'),
                      '--coq-output-dir=' + str(sq), '--coq-logic-path=VsigCmp'], run, run / 'strategy.log', 300)
        self.gate('CMP StrategyCheck rc=0', rc == 0, open(run / 'strategy.log').read()[-300:])
        g = sha(sq / 'cmp_strategy_goal.v')
        self.gate('CMP strategy goal sha256 == ledger', g == self.cx['strategy_goal_sha256'], g)
        pr = self.pkg / 'proof'
        coq = run / 'coq'
        for d in ('VektoSpec', 'CmpLogic', 'VsigCmp'):
            (coq / d).mkdir(parents=True)
        shutil.copyfile(self.pkg / 'spec/observation.v', coq / 'VektoSpec/Observation.v')
        for f in (pr / 'bridge/Cmp').glob('*.v'):
            shutil.copyfile(f, coq / 'CmpLogic' / f.name)
        shutil.copyfile(sq / 'cmp_strategy_goal.v', coq / 'VsigCmp/cmp_strategy_goal.v')
        shutil.copyfile(q / 'comparator_goal.v', coq / 'VsigCmp/comparator_goal.v')
        for f in (pr / 'coq/VsigCmp').glob('*.v'):
            shutil.copyfile(f, coq / 'VsigCmp' / f.name)
        qs = ['-Q', str(coq / 'VektoSpec'), 'VektoSpec', '-Q', str(coq / 'CmpLogic'), 'CmpLogic', '-Q', str(coq / 'VsigCmp'), 'VsigCmp']
        logs = run / 'logs'
        logs.mkdir()
        allsrc = [coq / 'VektoSpec/Observation.v'] + sorted((coq / 'CmpLogic').glob('*.v')) + [coq / 'VsigCmp/cmp_strategy_proof.v', coq / 'VsigCmp/comparator_checked.v']
        bad = self.forbidden(allsrc)
        self.gate('CMP proof sources contain no Admitted/Axiom/Parameter/admit', not bad, str(bad[:3]))
        for d, f in (('VektoSpec', 'Observation'), ('CmpLogic', 'ListBridge'), ('CmpLogic', 'CmpLogic'), ('VsigCmp', 'cmp_strategy_goal'),
                     ('VsigCmp', 'cmp_strategy_proof'), ('VsigCmp', 'comparator_goal'), ('VsigCmp', 'comparator_checked')):
            rc = self.coqc(qs, f + '.v', coq / d, logs / (f + '.log'), 7200)
            print('coq(cmp)', f, rc, flush=True)
            self.gate('CMP coqc %s/%s.v' % (d, f), rc == 0, open(logs / (f + '.log')).read()[-600:] if rc else '')
            if rc:
                return False
        fields = self.fields((coq / 'VsigCmp/comparator_goal.v').read_text())
        probe = 'Require VsigCmp.comparator_checked.\n' + ''.join('Print Assumptions VsigCmp.comparator_checked.CheckedComparator.%s.\n' % n for n, _ in fields)
        sn = re.findall(r'^\s*Axiom (cmp_strategy\d+_correctness) :', (coq / 'VsigCmp/cmp_strategy_goal.v').read_text(), re.M)
        probe += ''.join('Print Assumptions VsigCmp.comparator_checked.CheckedComparator.%s.\n' % n for n in sn)
        (coq / 'VsigCmp/CmpFinal.v').write_text(probe)
        rc = self.coqc(qs, 'CmpFinal.v', coq / 'VsigCmp', logs / 'CmpFinal.log', 7200)
        self.gate('CMP Final: Print Assumptions file typechecks', rc == 0, open(logs / 'CmpFinal.log').read()[-600:] if rc else '')
        if rc:
            return False
        n = len(fields) + len(sn)
        self.gate('CMP comparator VC count == ledger (%d VCs + %d strategies)' % (len(fields), len(sn)), len(fields) == self.cx['witnesses'] and len(sn) == self.cx['strategies'], '%d %d' % (len(fields), len(sn)))
        seen, extra = parse_assumptions(open(logs / 'CmpFinal.log').read(), load_allow(self.pkg / 'proof/assumptions-allowlist.txt'), n)
        self.gate('CMP Print Assumptions of %d targets only allowlisted axioms (%d distinct)' % (n, len(seen)), not extra, str(extra))
        return True

    # ------------------------------------------------------------------ spec.c
    def spec(self, rvv_coq, cmp_coq):
        self.run.mkdir(parents=True, exist_ok=True)
        assert not any(self.run.iterdir()), 'run directory must be empty'
        run = self.run
        pk = self.pkg
        q, flat = run / 'q', run / 'flat'
        q.mkdir()
        flat.mkdir()
        unit = run / 'unit.c'
        unit.write_text((pk / 'contracts/spec_frontend.h.in').read_text() + (pk / 'proof/bridge/bridge.c').read_text() + (pk / 'spec.c').read_text())
        rc = self.sh(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I' + str(pk), unit, '-o', flat / 'spec.c'], run, run / 'cpp.log', 60)
        assert rc == 0, 'cpp failed on spec.c'
        rc = self.sh([self.env, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                      '--input-file=' + str(flat / 'spec.c'), '--coq-output-dir=' + str(q), '--coq-logic-path=VsigSpec',
                      '-slp', str(pk / 'proof/c/VsigRvv'), 'VsigRvv'], run, run / 'qcp.log', 900)
        self.gate('SPEC QCP rc=0 on spec.c', rc == 0, open(run / 'qcp.log').read()[-300:])
        self.callee_contracts(flat / 'spec.c')
        if rc:
            return False
        g = sha(q / 'spec_goal.v')
        self.gate('SPEC QCP goal sha256 == ledger', g == self.sx['goal_sha256'], g)
        coq = run / 'coq' / 'VsigSpec'
        coq.mkdir(parents=True)
        shutil.copyfile(q / 'spec_goal.v', coq / 'spec_goal.v')
        shutil.copyfile(pk / 'proof/coq/VsigSpec/Model.v', coq / 'Model.v')
        shutil.copyfile(pk / 'proof/coq/VsigSpec/spec_checked.v', coq / 'spec_checked.v')
        qs = ['-Q', str(Path(rvv_coq) / 'SigLanes'), 'SigLanes', '-Q', str(Path(rvv_coq) / 'VsigRvv'), 'VsigRvv',
              '-Q', str(Path(cmp_coq) / 'VektoSpec'), 'VektoSpec', '-Q', str(coq), 'VsigSpec']
        logs = run / 'logs'
        logs.mkdir()
        bad = self.forbidden([coq / 'Model.v', coq / 'spec_checked.v'])
        self.gate('SPEC proof sources contain no Admitted/Axiom/Parameter/admit', not bad, str(bad[:3]))
        for f in ('Model', 'spec_goal', 'spec_checked'):
            rc = self.coqc(qs, f + '.v', coq, logs / (f + '.log'), 7200)
            print('coq(spec)', f, rc, flush=True)
            self.gate('SPEC coqc %s.v' % f, rc == 0, open(logs / (f + '.log')).read()[-600:] if rc else '')
            if rc:
                return False
        fields = self.fields((coq / 'spec_goal.v').read_text())
        probe = 'Require VsigSpec.spec_checked.\n' + ''.join('Print Assumptions VsigSpec.spec_checked.Checked.%s.\n' % n for n, _ in fields)
        (coq / 'SpecFinal.v').write_text(probe)
        rc = self.coqc(qs, 'SpecFinal.v', coq, logs / 'SpecFinal.log', 7200)
        self.gate('SPEC Final: Print Assumptions file typechecks', rc == 0, open(logs / 'SpecFinal.log').read()[-600:] if rc else '')
        if rc:
            return False
        self.gate('SPEC VC count == ledger (%d)' % len(fields), len(fields) == self.sx['witnesses'], str(len(fields)))
        seen, extra = parse_assumptions(open(logs / 'SpecFinal.log').read(), load_allow(pk / 'proof/assumptions-allowlist.txt'), len(fields))
        self.gate('SPEC Print Assumptions of %d VCs only allowlisted axioms (%d distinct)' % (len(fields), len(seen)), not extra, str(extra))
        return True
