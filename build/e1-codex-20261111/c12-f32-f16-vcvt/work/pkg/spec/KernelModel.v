From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C12 Require Import BlockModels.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Definition c12_bmap (F : list fp32) : list Z :=
 map (fun f => hd 0 (b_block 1 [bits_of_fp32 f])) F.
Definition c12_loaded (i vl : Z) (F : list fp32) (V : list Z) : Prop :=
  sublist 0 vl V = rv_vle_f32_list vl (sublist (i-vl) (Zlength F) F).
Lemma c12_bmap_length : forall F, Zlength (c12_bmap F) = Zlength F.
Proof. intros. unfold c12_bmap. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma c12_bmap_empty : c12_bmap [] = []. Proof. reflexivity. Qed.
Print Assumptions c12_bmap_length.
Print Assumptions c12_bmap_empty.

Definition c12_amap (F:list fp32):list Z := map (fun f => hd 0 (a_block4 [bits_of_fp32 f;0;0;0])) F.

(* [VEKTO-C-017]: every logical input is non-NaN; infinities are included. *)
Definition c12_no_nan (F:list fp32) : Prop :=
 Forall (fun f => NeonLib.isnan (bits_of_fp32 f) = false) F.
