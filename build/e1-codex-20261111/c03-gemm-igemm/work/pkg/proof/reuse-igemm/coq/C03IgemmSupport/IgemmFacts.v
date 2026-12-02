From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From C03Gemm Require Import VectorModel OutputState Progress.
From FloatIndirect Require Import InputMapping.
Require Import IgemmModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Theorem igemm_vfma_acc_vec : forall K zero offset entries refs blocks j k n col W C X Y R,
 0<K -> input_mapping K zero offset entries refs blocks ->
 0<=j<Zlength refs -> 0<=k<K ->
 acc_vec n (total_depth K refs) (j*K+k) col (flat_inputs blocks refs K) W C ->
 broadcast X (GemmModel.ibits (input_window blocks refs K j) k) ->
 weights_vec n (total_depth K refs) (j*K+k) col W Y ->
 NeonLib.n_vfmaq_f32_rel C X Y R ->
 acc_vec n (total_depth K refs) (j*K+k+1) col (flat_inputs blocks refs K) W R.
Proof.
 intros. apply (vfma_acc_vec n (total_depth K refs) (j*K+k) col
  (flat_inputs blocks refs K) W C X Y R);try assumption.
 - nia.
 - rewrite (flat_input_bits K zero offset entries refs blocks j k) by assumption.
   assumption.
Qed.
Theorem single_row_uniform : forall c cm n k A W lo hi start finish,
 start<=finish ->
 out_state 1 c cm n k A W lo hi (advance (uniform start) 0 finish) |--
 out_state 1 c cm n k A W lo hi (uniform finish).
Proof.
 intros. apply out_state_progress. intros j Hj.
 assert (j=0) by lia. subst j.
 unfold advance,uniform. rewrite Z.eqb_refl. apply Z.max_r;assumption.
Qed.
Set Printing All.
Print Assumptions igemm_vfma_acc_vec.
Print Assumptions single_row_uniform.
