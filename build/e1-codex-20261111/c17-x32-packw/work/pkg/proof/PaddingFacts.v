(* Diagnostic model facts. These are NOT source-level kernel VC proofs.
   No equivalence contract is narrowed or discharged by these facts. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From NeonLib Require Import NeonLib.
Import ListNotations.
Open Scope Z_scope.

(* In Bopt's odd-channel tail, vset replaces the entire second component
   by the full-length broadcast-zero vector.  Initial tuple and first
   component are arbitrary, including inactive cells. *)
Lemma rvv_odd_padding_zero : forall N T W,
  0 < N -> Zlength T = 2*N ->
  Znth 1 (rv_vsseg_list 2 N 1
    (rv_vset_list N 1 (rv_vset_list N 0 T W)
      (rv_vmv_v_x_u32_list N 0))) 0 = 0.
Proof.
  intros N T W HN HT.
  rewrite rv_vsseg_lane by lia.
  replace ((1 mod 2) * N + 1 / 2) with N by
    (rewrite Z.mod_small by lia; rewrite Z.div_small by lia; lia).
  rewrite rv_vset_lane by (rewrite Zlength_vset, HT; lia).
  replace (1*N <=? N) with true by (symmetry; apply Z.leb_le; lia).
  replace (N <? (1+1)*N) with true by (symmetry; apply Z.ltb_lt; lia).
  simpl andb.
  replace (N-1*N) with 0 by lia.
  unfold rv_vmv_v_x_u32_list.
  rewrite Znth_vgen by lia.
  reflexivity.
Qed.

Lemma rvv_odd_real_weight : forall N T W,
  0 < N -> Zlength T = 2*N ->
  Znth 0 (rv_vsseg_list 2 N 1
    (rv_vset_list N 1 (rv_vset_list N 0 T W)
      (rv_vmv_v_x_u32_list N 0))) 0 = Znth 0 W 0.
Proof.
  intros N T W HN HT.
  rewrite rv_vsseg_lane by lia.
  replace ((0 mod 2) * N + 0 / 2) with 0 by
    (rewrite Z.mod_small by lia; rewrite Z.div_small by lia; lia).
  rewrite rv_vset_lane by (rewrite Zlength_vset, HT; lia).
  replace (1*N <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  simpl andb.
  rewrite rv_vset_lane by (rewrite HT; lia).
  replace (0*N <=? 0) with true by (symmetry; apply Z.leb_le; lia).
  replace (0 <? (0+1)*N) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (0-0*N) with 0 by lia.
  reflexivity.
Qed.

Lemma neon_null_bias_writes_two : n_vmov_n_u32 0 = [0;0].
Proof. vm_compute. reflexivity. Qed.

(* Full-state counterexample in the write-footprint model, independently
   reproduced by the frozen original C kernels under QEMU.  The link from
   the complete C bodies to this state is not yet formally established. *)
Definition odd_bias_A : list Z := [1065353216;3735928559;1073741824;3735928559].
Definition odd_bias_B : list Z := [1065353216;3735928559;1073741824;0].
Definition odd_null_A : list Z := [0;0;1073741824;3735928559].
Definition odd_null_B : list Z := [0;3735928559;1073741824;0].

Lemma odd_bias_model_differs : odd_bias_A <> odd_bias_B.
Proof. discriminate. Qed.
Lemma odd_null_model_differs : odd_null_A <> odd_null_B.
Proof. discriminate. Qed.

Print Assumptions rvv_odd_padding_zero.
Print Assumptions rvv_odd_real_weight.
Print Assumptions neon_null_bias_writes_two.
Print Assumptions odd_bias_model_differs.
Print Assumptions odd_null_model_differs.
