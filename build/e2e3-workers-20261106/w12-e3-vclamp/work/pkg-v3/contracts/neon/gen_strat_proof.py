#!/usr/bin/env python3
"""Generate bytes_<t>_strategy_proof.v (proofs of the 14 byte-array strategy rules of the NEON/AVX units).

  gen_strat_proof.py <s8|u8> <out.v> [LogicPath]
"""
import sys

T = sys.argv[1]
OUT = sys.argv[2]
LP = sys.argv[3] if len(sys.argv) > 3 else 'VclampNeon'
ARR = 'CharArray' if T == 's8' else 'UCharArray'
CH = 'CHAR' if T == 's8' else 'UCHAR'
SZ = 'sizeof_char' if T == 's8' else 'sizeof_uchar'

HEAD = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From @LP@ Require Import bytes_@T@_strategy_goal.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VclampNeon.NeonModel.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma bytes_@T@_strategy12_correctness : bytes_@T@_strategy12.
Proof.
  pre_process_default.
  replace (p + a * sizeof (@CH@) + b * sizeof (@CH@)) with (p + (a + b) * sizeof (@CH@))
    by (rewrite @SZ@; lia).
  cancel.
Qed.

Lemma bytes_@T@_strategy13_correctness : bytes_@T@_strategy13.
Proof.
  pre_process_default.
  replace (p + a * sizeof (@CH@) + b * sizeof (@CH@)) with (p + (a + b) * sizeof (@CH@))
    by (rewrite @SZ@; lia).
  cancel.
Qed.

Lemma bytes_@T@_strategy14_correctness : bytes_@T@_strategy14.
Proof.
  pre_process_default.
  replace (p + (a + b) * sizeof (@CH@)) with (p + a * sizeof (@CH@) + b * sizeof (@CH@))
    by (rewrite @SZ@; lia).
  cancel.
Qed.

Lemma bytes_@T@_strategy15_correctness : bytes_@T@_strategy15.
Proof.
  pre_process_default.
  replace (p + (a + b) * sizeof (@CH@)) with (p + a * sizeof (@CH@) + b * sizeof (@CH@))
    by (rewrite @SZ@; lia).
  cancel.
Qed.

Lemma bytes_@T@_strategy1_correctness : bytes_@T@_strategy1.
Proof.
  pre_process_default.
  subst q n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma bytes_@T@_strategy3_correctness : bytes_@T@_strategy3.
Proof.
  pre_process_default.
  subst n.
  Intros_p H.
  subst l.
  rewrite @ARR@.full_empty.
  entailer!.
Qed.

Lemma bytes_@T@_strategy4_correctness : bytes_@T@_strategy4.
Proof.
  pre_process_default.
  subst q n2.
  cancel.
Qed.

Lemma bytes_@T@_strategy6_correctness : bytes_@T@_strategy6.
Proof.
  pre_process_default.
  subst n.
  rewrite @ARR@.undef_full_empty.
  entailer!.
Qed.

Lemma bytes_@T@_strategy10_correctness : bytes_@T@_strategy10.
Proof.
  pre_process_default.
  prop_apply (@ARR@.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite <- H.
    apply Zlength_nonneg.
Qed.

Lemma bytes_@T@_strategy2_correctness : bytes_@T@_strategy2.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (@ARR@.full_split_to_full p m n l).
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l2.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma bytes_@T@_strategy5_correctness : bytes_@T@_strategy5.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (@ARR@.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial.
    lia.
  - cancel.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma bytes_@T@_strategy9_correctness : bytes_@T@_strategy9.
Proof.
  pre_process_default.
  subst q.
  prop_apply (@ARR@.full_Zlength (p + n1 * sizeof (@CH@)) n2 l2).
  Intros.
  assert (HM : @ARR@.full p n1 l1 ** @ARR@.full (p + n1 * sizeof (@CH@)) n2 l2
               |-- @ARR@.full p (n1 + n2) (l1 ++ l2)).
  { pose proof (@ARR@.full_merge_to_full p n1 (n1 + n2) l1 l2) as H1.
    replace (n1 + n2 - n1) with n2 in H1 by lia.
    apply H1.
    pose proof (Zlength_nonneg l2).
    lia. }
  sep_apply HM.
  cancel.
Qed.

Lemma bytes_@T@_strategy7_correctness : bytes_@T@_strategy7.
Proof.
  pre_process_default.
  subst n.
  prop_apply (@ARR@.full_Zlength p 0 l).
  Intros.
  match goal with Hz : Zlength l = 0 |- _ => rename Hz into HL end.
  destruct l.
  - rewrite @ARR@.full_empty.
    entailer!.
  - rewrite Zlength_cons in HL.
    pose proof (Zlength_nonneg l).
    lia.
Qed.

Lemma bytes_@T@_strategy8_correctness : bytes_@T@_strategy8.
Proof.
  pre_process_default.
  subst n.
  rewrite @ARR@.undef_full_empty.
  entailer!.
Qed.
'''
text = HEAD.replace('@T@', T).replace('@ARR@', ARR).replace('@CH@', CH).replace('@SZ@', SZ).replace('@LP@', LP)
open(OUT, 'w').write(text)
