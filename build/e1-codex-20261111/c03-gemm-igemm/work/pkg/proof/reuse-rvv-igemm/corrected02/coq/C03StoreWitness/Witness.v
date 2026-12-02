From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From C03Gemm Require Import OutputState.
Require Import RvvVector.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma zero_product_guard : forall nc delta : Z,
  (nc=0 \/ delta=0) <-> nc*delta=0.
Proof. intros. symmetry. apply Z.mul_eq_0. Qed.
Lemma address_difference : forall d canonical : Z,
  d-canonical=0 <-> d=canonical.
Proof. intros. lia. Qed.
Theorem store_witness_close : forall mr c cm n k A W lo hi P i off vl V d,
  1<=mr<=4 -> 0<=i<mr -> 0<=off<=P i -> 0<=vl -> off+vl<=n ->
  d-(c+i*cm+4*off)=0 -> rvv_result_vec vl n k off (Znth i A nil) W V lo hi ->
  FloatArray.full d vl (rv_vse_f32_list vl V) **
    out_frame mr c cm n k A W lo hi P i off vl |--
  out_state mr c cm n k A W lo hi (advance P i (off+vl)).
Proof.
  intros mr c cm n k A W lo hi P i off vl V d Hmr Hi Ho Hvl Hn Hd HV.
  assert (E:d=c+i*cm+4*off) by lia. rewrite E.
  apply out_state_close;try assumption.
  eapply store_active_window;eassumption.
Qed.
