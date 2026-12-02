#!/usr/bin/env python3
"""Generate bytes_<t>_strategy_proof.v of the AVX units: the NEON strategy proofs (ids 1-15) + ids 16/17/18.

  gen_strat_proof.py <s8|u8> <out.v> [LogicPath]
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

T, OUT = sys.argv[1], sys.argv[2]
LP = sys.argv[3] if len(sys.argv) > 3 else 'VclampAvx'
ARR = 'CharArray' if T == 's8' else 'UCharArray'
CH = 'CHAR' if T == 's8' else 'UCHAR'
SZ = 'sizeof_char' if T == 's8' else 'sizeof_uchar'
here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as d:
    tmp = Path(d) / 'n.v'
    subprocess.check_call([sys.executable, str(here.parent / 'neon' / 'gen_strat_proof.py'), T, str(tmp), LP])
    text = tmp.read_text()
text = text.replace('VclampNeon.NeonModel', 'VclampAvx.AvxModel')
EXTRA = '''
Lemma bytes_@T@_undef1 : forall p, @ARR@.undef_full p 1 |-- p # @TY@ |->_.
Proof.
  intros.
  unfold @ARR@.undef_full, store_undef_array.
  simpl.
  replace (p + 0) with p by lia.
  entailer!.
Qed.

Lemma bytes_@T@_strategy16_correctness : bytes_@T@_strategy16.
Proof.
  pre_process_default.
  subst q n2.
  sep_apply (UIntArray.full_to_undef_full p n1 l).
  cancel.
Qed.

Lemma bytes_@T@_strategy17_correctness : bytes_@T@_strategy17.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (@ARR@.undef_full_split_to_undef_full p 1 n).
  - dump_pre_spatial. lia.
  - replace (p + 1 * sizeof (@CH@)) with (p + 1) by (rewrite @SZ@; lia).
    sep_apply (bytes_@T@_undef1 p).
    cancel.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma bytes_@T@_strategy18_correctness : bytes_@T@_strategy18.
Proof.
  pre_process_default.
  unfold @ARR@.full, store_array.
  simpl.
  replace (p + 0) with p by lia.
  entailer!.
Qed.
'''
TY = 'Char' if T == 's8' else 'UChar'
text += EXTRA.replace('@T@', T).replace('@ARR@', ARR).replace('@CH@', CH).replace('@SZ@', SZ).replace('@TY@', TY)
Path(OUT).write_text(text)
