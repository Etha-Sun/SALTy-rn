(* Integer provider for R53. The C host body still calls real libm floor. *)
From Coq Require Import ZArith Reals Lia List Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From CommonLib Require Import FloorModel.
Local Open Scope Z_scope.

Definition common_floor_i64_model (x : Z) : Z :=
  Binary.Btrunc 53 1024 (common_floor_exec (fp64_of_Z x)).

Theorem common_floor_i64_exact : forall x,
  -common_floor_limit <= x <= common_floor_limit ->
  common_floor_i64_model x = x.
Proof.
  intros x Hx.
  unfold common_floor_i64_model.
  rewrite common_floor_exec_model, common_floor_integer by exact Hx.
  apply eq_IZR.
  rewrite Binary.Btrunc_correct by reflexivity.
  rewrite (proj1 (common_fp64_of_Z_exact x Hx)).
  rewrite round_FIX_IZR, Ztrunc_IZR. reflexivity.
Qed.

Theorem common_floor_i64_cast_safe : forall x,
  -common_floor_limit <= x <= common_floor_limit ->
  -9223372036854775808 <= common_floor_i64_model x <= 9223372036854775807.
Proof.
  intros x Hx. rewrite common_floor_i64_exact by exact Hx.
  unfold common_floor_limit in Hx. lia.
Qed.

Theorem common_floor_i64_contract : forall x,
  -9007199254740991 <= x <= 9007199254740991 -> common_floor_i64_model x = x.
Proof. intros x Hx. apply common_floor_i64_exact. exact Hx. Qed.

Lemma common_floor_i64_witness : common_floor_i64_model 1 = 1.
Proof. apply common_floor_i64_exact. unfold common_floor_limit. lia. Qed.

Definition common_floor_i64_observationb (x result reference : Z) : bool :=
  (Z.leb (-common_floor_limit) x && Z.leb x common_floor_limit &&
   Z.eqb result x && Z.eqb reference x)%bool.

Lemma common_floor_i64_observation_sound : forall x result reference,
  common_floor_i64_observationb x result reference = true ->
  common_floor_i64_model x = result /\ common_floor_i64_model x = reference.
Proof.
  intros x result reference. unfold common_floor_i64_observationb.
  repeat rewrite andb_true_iff. rewrite !Z.leb_le, !Z.eqb_eq.
  intros [[[Hl Hu] ->] ->]. split; apply common_floor_i64_exact; lia.
Qed.

Lemma common_floor_i64_rows_sound : forall rows : list (Z * Z * Z),
  forallb (fun row => let '(x, y, z) := row in common_floor_i64_observationb x y z) rows = true ->
  Forall (fun row => let '(x, y, z) := row in
    common_floor_i64_model x = y /\ common_floor_i64_model x = z) rows.
Proof.
  intros rows H. apply Forall_forall. intros [[x y] z] Hin.
  apply common_floor_i64_observation_sound.
  rewrite forallb_forall in H. exact (H _ Hin).
Qed.
