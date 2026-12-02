(* Unsigned R53 provider. C unsigned input supplies the lower bound zero. *)
From Coq Require Import ZArith Lia List Bool.
From CommonLib Require Import FloorModel FloorI64.
Local Open Scope Z_scope.

(* On the stated domain, signed and unsigned C casts both equal truncation;
   their different representable ranges are discharged separately below. *)
Definition common_floor_u64_model : Z -> Z := common_floor_i64_model.

Theorem common_floor_u64_exact : forall x,
  0 <= x <= common_floor_limit -> common_floor_u64_model x = x.
Proof.
  intros x Hx. unfold common_floor_u64_model.
  apply common_floor_i64_exact. unfold common_floor_limit in *. lia.
Qed.

Theorem common_floor_u64_cast_safe : forall x,
  0 <= x <= common_floor_limit ->
  0 <= common_floor_u64_model x <= 18446744073709551615.
Proof.
  intros x Hx. rewrite common_floor_u64_exact by exact Hx.
  unfold common_floor_limit in Hx. lia.
Qed.

Theorem common_floor_u64_contract : forall x,
  0 <= x -> x <= 9007199254740991 -> common_floor_u64_model x = x.
Proof. intros x Hl Hu. apply common_floor_u64_exact. split; assumption. Qed.

Lemma common_floor_u64_witness : common_floor_u64_model 0 = 0.
Proof. apply common_floor_u64_exact. unfold common_floor_limit. lia. Qed.

Definition common_floor_u64_observationb (x result reference : Z) : bool :=
  (Z.leb 0 x && Z.leb x common_floor_limit &&
   Z.eqb result x && Z.eqb reference x)%bool.

Lemma common_floor_u64_observation_sound : forall x result reference,
  common_floor_u64_observationb x result reference = true ->
  common_floor_u64_model x = result /\ common_floor_u64_model x = reference.
Proof.
  intros x result reference. unfold common_floor_u64_observationb.
  repeat rewrite andb_true_iff. rewrite !Z.leb_le, !Z.eqb_eq.
  intros [[[Hl Hu] ->] ->]. split; apply common_floor_u64_exact; lia.
Qed.

Lemma common_floor_u64_rows_sound : forall rows : list (Z * Z * Z),
  forallb (fun row => let '(x, y, z) := row in common_floor_u64_observationb x y z) rows = true ->
  Forall (fun row => let '(x, y, z) := row in
    common_floor_u64_model x = y /\ common_floor_u64_model x = z) rows.
Proof.
  intros rows H. apply Forall_forall. intros [[x y] z] Hin.
  apply common_floor_u64_observation_sound.
  rewrite forallb_forall in H. exact (H _ Hin).
Qed.
