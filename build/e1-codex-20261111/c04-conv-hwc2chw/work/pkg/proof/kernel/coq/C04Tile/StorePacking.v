(* Concrete packing and store maps from the pinned intrinsic library. *)
From Coq Require Import ZArith List Lia Logic.FunctionalExtensionality.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Join Require Import OutputMemory OutputBridge.
From C04Tile Require Import GenericTileModel.
Import ListNotations.
Local Open Scope Z_scope.
Lemma store_two_values : forall O p V,
 put_store_two O p V=hc_write_values O p [of32(lane 0 V);of32(lane 1 V)].
Proof.
 intros;apply functional_extensionality;intro q.
 unfold put_store_two,c04_output_put,c04_put,hc_write_values,hc_output_put,hc_put.
 destruct (Z.eqb_spec q p);destruct (Z.eqb_spec q (p+4));try lia;reflexivity.
Qed.
Lemma zip1_low : forall X Y,
 n_vget_low_f32(n_vzip1q_f32 X Y)=[lane 0 X;lane 0 Y].
Proof. reflexivity. Qed.
Lemma zip1_high : forall X Y,
 n_vget_high_f32(n_vzip1q_f32 X Y)=[lane 1 X;lane 1 Y].
Proof. reflexivity. Qed.
Lemma zip2_low : forall X Y,
 n_vget_low_f32(n_vzip2q_f32 X Y)=[lane 2 X;lane 2 Y].
Proof. reflexivity. Qed.
Lemma zip2_high : forall X Y,
 n_vget_high_f32(n_vzip2q_f32 X Y)=[lane 3 X;lane 3 Y].
Proof. reflexivity. Qed.
Print Assumptions store_two_values.
Print Assumptions zip1_low.
Print Assumptions zip1_high.
Print Assumptions zip2_low.
Print Assumptions zip2_high.
