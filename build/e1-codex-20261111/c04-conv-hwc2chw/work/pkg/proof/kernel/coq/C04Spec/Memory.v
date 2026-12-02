(* The single-cell borrow proof is adapted from the historical kernel's
   MemoryFacts.v. Array windows are borrowed, then returned, so readonly
   aliases do not acquire duplicate ownership. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib ArrayLib.
From C04Spec Require Import Model.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Fixpoint pop (F : ROMap) (p : Z) : ROMap :=
  match F with [] => [] | (q,v)::rest => if p =? q then rest else (q,v)::pop rest p end.

Lemma ro_pop : forall F p, present F p ->
  ro_data F --||-- (p # Float |-> get F p) ** ro_data (pop F p).
Proof.
  induction F as [|[q v] F IH]; intros p H.
  - unfold present in H; contradiction.
  - unfold present in H; cbn [get] in H.
    cbn [ro_data pop get].
    destruct (Z.eqb_spec p q) as [E|E].
    + subst p; split; entailer!.
    + assert (Hin : present F p).
      { unfold present. destruct H as [H|H]; [inversion H; congruence | exact H]. }
      destruct (IH p Hin) as [HF HB].
      cbn [ro_data]. split; [sep_apply HF | sep_apply HB]; entailer!.
Qed.

Fixpoint snapshot_n (F : ROMap) (p : Z) (n : nat) : list fp32 :=
  match n with O => [] | S k => get F p :: snapshot_n (pop F p) (p+4) k end.
Fixpoint rest_n (F : ROMap) (p : Z) (n : nat) : ROMap :=
  match n with O => F | S k => rest_n (pop F p) (p+4) k end.
Fixpoint readable_n (F : ROMap) (p : Z) (n : nat) : Prop :=
  match n with O => True | S k => present F p /\ readable_n (pop F p) (p+4) k end.
Fixpoint cells_at (p : Z) (values : list fp32) : Assertion :=
  match values with [] => emp | v::rest => (p # Float |-> v) ** cells_at (p+4) rest end.
Definition snapshot F p n := snapshot_n F p (Z.to_nat n).
Definition rest_map F p n := rest_n F p (Z.to_nat n).
Definition readable F p n := 0 <= n /\ readable_n F p (Z.to_nat n).
Definition loan_frame F p n : Assertion :=
  “ readable F p n ” && ro_data (rest_map F p n).

Lemma snapshot_length : forall F p n, length (snapshot_n F p n) = n.
Proof. intros F p n; revert F p; induction n; intros; cbn; auto. Qed.

Lemma borrow_cells : forall n F p, readable_n F p n ->
  ro_data F --||-- cells_at p (snapshot_n F p n) ** ro_data (rest_n F p n).
Proof.
  induction n as [|n IH]; intros F p H.
  - cbn; split; entailer!.
  - cbn [readable_n] in H. destruct H as [Hpresent Htail].
    destruct (ro_pop F p Hpresent) as [HF HB].
    destruct (IH (pop F p) (p+4) Htail) as [HT HBt].
    cbn [cells_at snapshot_n rest_n].
    split.
    + sep_apply HF. sep_apply HT. entailer!.
    + sep_apply HBt. sep_apply HB. entailer!.
Qed.

Lemma cells_array : forall values base lo,
  cells_at (base+4*lo) values --||--
  FloatArray.seg base lo (lo+Zlength values) values.
Proof.
  induction values as [|v values IH]; intros base lo.
  - unfold FloatArray.seg. cbn [cells_at store_array_rec Zlength].
    split; entailer!; rewrite Zlength_nil; lia.
  - unfold FloatArray.seg in *.
    cbn [cells_at store_array_rec].
    unfold StoreFloatAsElement.storeA.
    rewrite sizeof_float in *.
    rewrite Zlength_cons.
    replace (lo + Z.succ (Zlength values)) with ((lo+1)+Zlength values) by lia.
    replace (base+4*lo+4) with (base+4*(lo+1)) by lia.
    destruct (IH base (lo+1)) as [HF HB].
    replace (base+lo*4) with (base+4*lo) by lia.
    split; [sep_apply HF | sep_apply HB]; entailer!.
Qed.

Lemma borrow_array : forall F p n, 0 <= n -> readable_n F p (Z.to_nat n) ->
  ro_data F --||-- FloatArray.full p n (snapshot_n F p (Z.to_nat n)) **
                  ro_data (rest_n F p (Z.to_nat n)).
Proof.
  intros F p n Hn Hread.
  pose proof (cells_array (snapshot_n F p (Z.to_nat n)) p 0) as E.
  rewrite Z.mul_0_r, Z.add_0_r, Z.add_0_l in E.
  rewrite Zlength_correct, snapshot_length, Z2Nat.id in E by lia.
  change (cells_at p (snapshot_n F p (Z.to_nat n)) --||--
          FloatArray.full p n (snapshot_n F p (Z.to_nat n))) in E.
  destruct E as [HE HB].
  destruct (borrow_cells (Z.to_nat n) F p Hread) as [HF HBack].
  split; [sep_apply HF; sep_apply HE | sep_apply HB; sep_apply HBack]; entailer!.
Qed.
Print Assumptions ro_pop.
Print Assumptions borrow_array.

Lemma lend_array : forall F p n, readable F p n ->
  ro_data F |-- FloatArray.full p n (snapshot F p n) ** loan_frame F p n.
Proof.
  intros F p n H. destruct H as [Hn Hr].
  pose proof (proj1 (borrow_array F p n Hn Hr)) as HB.
  unfold snapshot, loan_frame, rest_map. sep_apply HB. entailer!.
  split; assumption.
Qed.
Lemma return_array : forall F p n,
  loan_frame F p n ** FloatArray.full p n (snapshot F p n) |-- ro_data F.
Proof.
  intros F p n. unfold loan_frame. Intros.
  match goal with H : readable _ _ _ |- _ => destruct H as [Hn Hr] end.
  pose proof (proj2 (borrow_array F p n Hn Hr)) as HB.
  unfold snapshot, rest_map. sep_apply HB. entailer!.
Qed.
Print Assumptions lend_array.
Print Assumptions return_array.

Lemma present_address : forall F p, present F p <-> exists v, In (p,v) F.
Proof.
  intros F p; split.
  - intros H. exists (get F p); exact H.
  - revert p; induction F as [|[q x] F IH]; intros p [v H].
    + contradiction.
    + unfold present; cbn [get]. destruct (Z.eqb_spec p q).
      * subst; left; reflexivity.
      * right. apply IH. exists v. destruct H; [inversion H; congruence | exact H].
Qed.
Lemma present_pop_away : forall F p q, p <> q -> present F q -> present (pop F p) q.
Proof.
  intros F p q Hneq Hpresent. apply present_address.
  apply present_address in Hpresent.
  revert p q Hneq Hpresent.
  induction F as [|[a v] F IH]; intros p q Hneq [x Hin].
  - contradiction.
  - cbn [pop]. destruct (Z.eqb_spec p a) as [E|E].
    + subst p. exists x. destruct Hin; [inversion H; congruence | exact H].
    + destruct Hin as [H|H].
      * inversion H; subst. exists x; left; reflexivity.
      * destruct (IH p q Hneq (ex_intro _ x H)) as [z Hz]. exists z; right; exact Hz.
Qed.
Lemma window_readable_nat : forall n F p, window F p (Z.of_nat n) -> readable_n F p n.
Proof.
  induction n as [|n IH]; intros F p H; [exact I|].
  destruct H as [Hp [Hlen Hwin]]. cbn [readable_n]; split.
  - replace p with (p+4*0) by lia. apply Hwin. lia.
  - apply IH. split; [lia|]. split; [lia|].
    intros i Hi. apply present_pop_away; [lia|].
    replace (p+4+4*i) with (p+4*(i+1)) by lia.
    apply Hwin. lia.
Qed.
Lemma window_readable : forall F p n, window F p n -> readable F p n.
Proof.
  intros F p n H. assert (Hn:0<=n) by (destruct H as [_ [Hn _]]; exact Hn).
  split; [exact Hn|]. apply window_readable_nat.
  rewrite Z2Nat.id by exact Hn. exact H.
Qed.
Lemma window_sub : forall F base count p n,
  window F base count -> 0 <= n -> base <= p -> (p-base) mod 4 = 0 ->
  (p-base)/4+n <= count -> window F p n.
Proof.
  intros F base count p n [Hb [Hcount Hwin]] Hn Hbp Hmod Hbound.
  assert (Hdiv:0 <= (p-base)/4) by (apply Z.div_pos; lia).
  assert (Hp:p-base=4*((p-base)/4)) by (pose proof (Z.div_mod (p-base) 4 ltac:(lia)); lia).
  split; [lia|]. split; [exact Hn|]. intros i Hi.
  replace (p+4*i) with (base+4*((p-base)/4+i)) by lia.
  apply Hwin; lia.
Qed.
Print Assumptions window_readable.
Print Assumptions window_sub.
