"""common24.py: paths, imports and the Coq runner shared by probe_one.py / show_vc.py / master.py / gen_proofs24s.py of the x24 SSSE3 unit."""
import json
import os
import re
import subprocess
from pathlib import Path

d = Path(__file__).resolve().parent
W = d.parents[2]
R = Path('/srv/home/yuechunsun/tools/lean')
PRE = 'xnn_x24_transposec_ukernel__4x4_ssse3_'
BLD = W
P = BLD / 'proof/coq'
IMPORTS_TAIL = ('From XtLib Require Import XtLemmas XtPhase XtMemE XtOuter XtMemB XtRvvStride XtRvvMin XtRvvAlt XtRvvUl XtRvvAuto XtRvvAuto2 XtRvvAuto3 XtX86Bits XtX86Chain XtX86Aux XtX86Aux2 XtX86Rd XtX86Net XtX86Col XtX86Col2 XtX86Col3 XtX86Col4.\n'
                'From XtLibG Require Import XtAvxAuto.\n'
                'From XtLibG8 Require Import XtX8Auto XtX8Cut XtX8Cl XtX8To.\n'
                'From XtLibG24 Require Import XtX24Defs XtX24Net XtX24Col XtX24Chain XtX24Cut XtX24Geo XtX24Aux XtX24Geo2.\n')
OPQ = ('\nOpaque x86_mm_loadu_si128_b x86_mm_unpacklo_epi8 x86_mm_unpackhi_epi8 x86_mm_shuffle_epi8 x86_mm_or_si128 x86_mm_unpackhi_epi64 '
       'x86_mm_bsrli_si128 x86_mm_extract_epi16 x86_mm_cvtsi128_si32 xn24 xt_colok3 xt_cols xt_sx.\n')
FLAGS = json.loads((R / '.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]


def coq_cmd(g, stem, fname, tmo=None, mem=34359738368):
    return (['timeout', str(tmo or os.environ.get('XT_TMO', '900')), 'prlimit', '--as=%d' % mem, str(R / '.local/qcp/env-exec.sh'), 'coqc'] + FLAGS + [
        '-R', str(P / 'XtLib'), 'XtLib', '-R', str(P / 'VektoSpec'), 'VektoSpec', '-R', str(P / 'VektoRvv'), 'VektoRvv', '-R', str(P / 'X86Lib'), 'X86Lib',
        '-R', str(P / 'CommonLib'), 'CommonLib', '-R', str(W / 'x24/coq/XtLibG'), 'XtLibG', '-R', str(W / 'x24/coq/XtLibG8'), 'XtLibG8',
        '-R', str(W / 'x24/coq/XtLibG24'), 'XtLibG24', '-R', str(d / 'strat_out'), 'XtP', '-R', str(g), 'XtX24u_' + stem, fname])


def header(stem):
    g = d / ('gen_' + stem)
    goal = (g / (stem + '_exp_goal.v')).read_text()
    hdr = goal.split('(*----- Function')[0]
    imports = 'From XtX24u_%s Require Import %s_exp_goal.\n' % (stem, stem) + IMPORTS_TAIL
    return g, hdr, imports


def vc_names(stem):
    g = d / ('gen_' + stem)
    goal = (g / (stem + '_exp_goal.v')).read_text()
    return re.findall(r'^Axiom proof_of_(\S+) :', goal, re.M)
