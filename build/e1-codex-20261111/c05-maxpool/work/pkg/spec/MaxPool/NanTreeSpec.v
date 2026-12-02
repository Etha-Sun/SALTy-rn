From Coq Require Import ZArith Lia.
From MaxPool Require Import Model NanProjection.
Local Open Scope Z_scope.
Definition mp_nan_tree_bits (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Z) : Z :=
  let p01 := mp_restore_bits x0 x1 0 in
  let p018 := mp_restore_bits p01 x8 0 in
  let p23 := mp_restore_bits x2 x3 0 in
  let p45 := mp_restore_bits x4 x5 0 in
  let p67 := mp_restore_bits x6 x7 0 in
  let p2345 := mp_restore_bits p23 p45 0 in
  let p01678 := mp_restore_bits p018 p67 0 in
  mp_restore_bits p2345 p01678 0.

Definition mp_arm_tree_bits (x0 x1 x2 x3 x4 x5 x6 x7 x8:Z) : Z :=
  let p01:=NeonLib.NeonLib.nl_fmax x0 x1 in
  let p018:=NeonLib.NeonLib.nl_fmax p01 x8 in
  let p23:=NeonLib.NeonLib.nl_fmax x2 x3 in
  let p45:=NeonLib.NeonLib.nl_fmax x4 x5 in
  let p67:=NeonLib.NeonLib.nl_fmax x6 x7 in
  let p2345:=NeonLib.NeonLib.nl_fmax p23 p45 in
  let p01678:=NeonLib.NeonLib.nl_fmax p018 p67 in
  NeonLib.NeonLib.nl_fmax p2345 p01678.

Ltac nan_tree_word := first [assumption | lia |
  match goal with
  | |- 0<=mp_restore_bits _ _ _<4294967296 => apply mp_restore_bits_range32; nan_tree_word
  | |- 0<=mp_nan_project _<4294967296 => apply mp_nan_project_range; nan_tree_word
  | |- 0<=mp_nl_op _ _ _<4294967296 => apply mp_nl_op_range; nan_tree_word
  | |- 0<=NeonLib.NeonLib.nl_fmax ?a ?b<4294967296 =>
      change (0<=mp_nl_op false a b<4294967296); apply mp_nl_op_range; nan_tree_word
  end].

Lemma mp_restore_project_lift_left : forall minimum a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  mp_restore_bits (mp_nan_project a) b 0=mp_nan_project (mp_nl_op minimum a b).
Proof.
  intros minimum a b Ha Hb;rewrite (mp_restore_project_left a b Ha).
  apply mp_restore_matches_projection;assumption.
Qed.

Lemma mp_restore_project_lift_both : forall minimum a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  mp_restore_bits (mp_nan_project a) (mp_nan_project b) 0=mp_nan_project (mp_nl_op minimum a b).
Proof.
  intros minimum a b Ha Hb;rewrite (mp_restore_project_left a (mp_nan_project b) Ha),
    (mp_restore_project_right a b Hb).
  apply mp_restore_matches_projection;assumption.
Qed.

Lemma mp_nan_tree_projection : forall x0 x1 x2 x3 x4 x5 x6 x7 x8,
  0<=x0<4294967296 -> 0<=x1<4294967296 -> 0<=x2<4294967296 ->
  0<=x3<4294967296 -> 0<=x4<4294967296 -> 0<=x5<4294967296 ->
  0<=x6<4294967296 -> 0<=x7<4294967296 -> 0<=x8<4294967296 ->
  mp_nan_tree_bits x0 x1 x2 x3 x4 x5 x6 x7 x8=
  mp_nan_project (mp_arm_tree_bits x0 x1 x2 x3 x4 x5 x6 x7 x8).
Proof.
  intros;unfold mp_nan_tree_bits,mp_arm_tree_bits.
  rewrite (mp_restore_matches_projection false x0 x1),
    (mp_restore_matches_projection false x2 x3),
    (mp_restore_matches_projection false x4 x5),
    (mp_restore_matches_projection false x6 x7) by nan_tree_word.
  repeat first [
    match goal with |- context [mp_restore_bits (mp_nan_project ?a) (mp_nan_project ?b) 0] =>
      rewrite (mp_restore_project_lift_both false a b) by nan_tree_word end |
    match goal with |- context [mp_restore_bits (mp_nan_project ?a) ?b 0] =>
      is_var b; rewrite (mp_restore_project_lift_left false a b) by nan_tree_word end].
  reflexivity.
Qed.
