(* A concrete memory layout with a witness for every binary32 input word.
   Addresses are pairwise disjoint; the executable zero instance is in difftest.
   [VEKTO-C-017] excludes NaN input words. This is a pure contract-domain witness,
   as in the approved W22 template; spatial resources remain SL hypotheses. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From C12 Require Import KernelModel BlockEquality.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Definition c12_wchoose (cap a:Z) := Z.min cap a.
Lemma c12_wchoose_ok : forall cap, 0<cap -> vsl_ok cap (c12_wchoose cap).
Proof.
 intros cap H a Ha;unfold c12_wchoose,vsetvl_rel.
 destruct (Z_le_gt_dec a cap).
 - left;split;[assumption|apply Z.min_r;lia].
 - rewrite Z.min_l by lia.
   destruct (Z_lt_ge_dec a (2*cap)).
   + right;left;repeat split;lia.
   + right;right;split;lia.
Qed.
Theorem c12_spec_c017_domain_witness : forall cap b,
 0<cap -> 0<=b<4294967296 -> NeonLib.isnan (bits32 (of32 b)) = false ->
 0<4 /\ 4 mod 4=0 /\ 4096<>0 /\ 65536<>0 /\ 131072<>0 /\
 0<=4096 /\ 4096+4+12<=18446744073709551616 /\
 0<=65536 /\ 65536+4/2<=18446744073709551616 /\
 0<=131072 /\ 131072+4/2<=18446744073709551616 /\
 Zlength [of32 b]=4/4 /\ vsl_ok cap (c12_wchoose cap) /\
 c12_no_nan [of32 b] /\ c12_amap [of32 b]=c12_bmap [of32 b].
Proof.
 intros cap b Hcap Hb Hnan;change (4/2) with 2;change (4/4) with 1;repeat split;try lia;try reflexivity.
 - apply c12_wchoose_ok;assumption.
 - constructor;[exact Hnan|constructor].
 - apply c12_models_equivalent;constructor;[exact Hnan|constructor].
Qed.
Print Assumptions c12_wchoose_ok.
Print Assumptions c12_spec_c017_domain_witness.
