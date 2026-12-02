#!/usr/bin/env python3
"""probe_one.py <stem> <full vc name> <tactic text>: compile one lemma file (header of the goal + imports + tactic); rc 0 iff it compiles"""
import json
import os
import re
import subprocess
import sys
OPQ = '\nOpaque xt_nw xt_nwM xt_LD xt_Dm xt_pcM xt_LT xt_nwT xt_R1 xt_R2 xt_R3 xt_rg0 xt_rg1 xt_rg2 xt_rg3 xt_D8 xt_D4 xt_D2 xt_D1 xt_pcT8 xt_pcT4 xt_pcT2 xt_pcT1 x86_mm_loadu_si128_b x86_mm_unpacklo_epi8 x86_mm_unpackhi_epi8 x86_mm_unpacklo_epi16 x86_mm_unpackhi_epi16 x86_mm_unpacklo_epi32 x86_mm_unpackhi_epi32 x86_mm_unpacklo_epi64 x86_mm_unpackhi_epi64 x86_mm_srli_epi32 x86_mm_srli_epi64 x86_mm_cvtsi128_si32 x86_store_bytes_u.\n'
from pathlib import Path

d = Path(__file__).resolve().parent
W = d.parents[2]
R = Path('/srv/home/yuechunsun/tools/lean')
stem, name, tac = sys.argv[1], sys.argv[2], sys.argv[3]
g = d / ('gen_' + stem)
goal = (g / (stem + '_exp_goal.v')).read_text()
hdr = goal.split('(*----- Function')[0]
imports = ('From XtX8u_%s Require Import %s_exp_goal.\n' % (stem, stem) +
           'From XtLib Require Import XtLemmas XtPhase XtMemE XtOuter XtMemB XtRvvStride XtRvvMin XtRvvAlt XtRvvUl XtRvvAuto XtRvvAuto2 XtRvvAuto3 XtX86Bits XtX86Chain XtX86Aux XtX86Aux2 XtX86Rd XtX86Net XtX86Col.\n'
           'From XtLibG Require Import XtAvxAuto.\n'
           'From XtLibG8 Require Import XtX8Net XtX8Fp XtX8Auto XtX8Cut XtX8Chain XtX8ChainU XtX8ChainW XtX8Sh XtX8Tl XtX8Tb XtX8Tc XtX8Td XtX8Cl XtX8Tm XtX8Tn XtX8To.\n')
flags = json.loads((R / '.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
BLD = Path(os.environ.get('XT_BUILD', str(W)))
P = BLD / 'proof/coq'
pdir = g / 'probe'
pdir.mkdir(exist_ok=True)
short = re.sub(r'\W', '_', name)
f = pdir / ('q_%s_%d.v' % (short, abs(hash(tac)) % 100000))
f.write_text(hdr + '\n' + imports + OPQ + '\nLemma proof_of_%s : %s.\nProof. unfold %s. %s.\nQed.\n' % (name, name, name, tac.replace('{NAME}', name)))
import os
cmd = ['timeout', os.environ.get('XT_TMO', '900'), 'prlimit', '--as=34359738368', str(R / '.local/qcp/env-exec.sh'), 'coqc'] + flags + [
    '-R', str(P / 'XtLib'), 'XtLib', '-R', str(P / 'VektoSpec'), 'VektoSpec', '-R', str(P / 'VektoRvv'), 'VektoRvv', '-R', str(P / 'X86Lib'), 'X86Lib',
    '-R', str(P / 'CommonLib'), 'CommonLib', '-R', str(W / 'x8/coq/XtLibG'), 'XtLibG', '-R', str(W / 'x8/coq/XtLibG8'), 'XtLibG8', '-R', str(d / 'strat_out'), 'XtP', '-R', str(g), 'XtX8u_' + stem, f.name]
r = subprocess.run(cmd, cwd=pdir, capture_output=True, text=True)
out = (r.stdout + r.stderr).strip().splitlines()
if r.returncode:
    print(' | '.join(out[-3:])[:300])
    f.unlink(missing_ok=True)
    sys.exit(1)
f.unlink(missing_ok=True)
