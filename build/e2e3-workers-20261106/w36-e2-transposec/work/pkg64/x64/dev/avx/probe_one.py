#!/usr/bin/env python3
"""probe_one.py <stem> <full vc name> <tactic text>: compile one lemma file (header of the goal + imports + tactic); rc 0 iff it compiles"""
import json
import re
import subprocess
import sys
from pathlib import Path

d = Path(__file__).resolve().parent
W = d.parents[2]
R = Path('/srv/home/yuechunsun/tools/lean')
stem, name, tac = sys.argv[1], sys.argv[2], sys.argv[3]
g = d / ('gen_' + stem)
goal = (g / (stem + '_exp_goal.v')).read_text()
hdr = goal.split('(*----- Function')[0]
imports = ('From XtAvxU_%s Require Import %s_exp_goal.\n' % (stem, stem) +
           'From XtLib Require Import XtLemmas XtPhase XtMemE XtOuter XtMemB XtRvvStride XtRvvMin XtRvvAlt XtRvvUl XtRvvAuto XtRvvAuto2 XtRvvAuto3 XtX86Bits XtX86Chain XtX86Aux XtX86Aux2 XtX86Rd XtX86Net XtX86Col.\n'
           'From XtLibG Require Import XtI64Mask XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits XtAvxAux2 XtAvxAuto XtAvxEnt XtAvxEnt2 XtAvxEnt3 XtAvxLoop XtAvxEnt4 XtAvxEnt5 XtAvxEnt6 XtAvxTail XtAvxEnt7 XtAvxEnt8.\n')
flags = json.loads((R / '.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
P = W / 'proof/coq'
pdir = g / 'probe'
pdir.mkdir(exist_ok=True)
short = re.sub(r'\W', '_', name)
f = pdir / ('q_%s_%d.v' % (short, abs(hash(tac)) % 100000))
f.write_text(hdr + '\n' + imports + '\nLemma proof_of_%s : %s.\nProof. unfold %s. %s.\nQed.\n' % (name, name, name, tac.replace('{NAME}', name)))
cmd = ['timeout', '900', 'prlimit', '--as=34359738368', str(R / '.local/qcp/env-exec.sh'), 'coqc'] + flags + [
    '-R', str(P / 'XtLib'), 'XtLib', '-R', str(P / 'VektoSpec'), 'VektoSpec', '-R', str(P / 'VektoRvv'), 'VektoRvv', '-R', str(P / 'X86Lib'), 'X86Lib',
    '-R', str(P / 'CommonLib'), 'CommonLib', '-R', str(W / 'x64/coq/XtLibG'), 'XtLibG', '-R', str(d / 'strat_out'), 'XtP', '-R', str(g), 'XtAvxU_' + stem, f.name]
r = subprocess.run(cmd, cwd=pdir, capture_output=True, text=True)
out = (r.stdout + r.stderr).strip().splitlines()
if r.returncode:
    print(' | '.join(out[-3:])[:300])
    f.unlink(missing_ok=True)
    sys.exit(1)
f.unlink(missing_ok=True)
