From Coq Require Import ZArith List.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Join Require Import OutputMemory.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Module N := NeonLib.NeonLib.
Definition put_store_two (O:OutState) (p:Z) (V:list Z) :=
 c04_output_put (c04_output_put O (p+4) (N.of32 (N.lane 1 V))) p (N.of32 (N.lane 0 V)).
Lemma return_store_two : forall W O p V,
 out_loan_two W O p ** FloatArray.full p 2 (N.n_vst1_f32 V) |--
 out_data W (put_store_two O p V).
Proof.
 intros. unfold put_store_two.
 change (out_loan_two W O p ** FloatArray.full p 2 [N.of32 (N.lane 0 V);N.of32 (N.lane 1 V)] |--
 out_data W (c04_output_put (c04_output_put O (p+4) (N.of32 (N.lane 1 V))) p (N.of32 (N.lane 0 V)))).
 apply output_return_two_framed.
Qed.
Print Assumptions return_store_two.
