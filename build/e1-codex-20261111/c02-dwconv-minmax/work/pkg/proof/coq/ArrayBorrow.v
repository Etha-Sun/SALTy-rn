(* Borrow read-only contiguous windows from a shared finite-address map.
   This is separation-logic infrastructure, never an intrinsic contract. *)
From Coq Require Import ZArith List Lia Bool.
From Dwconv Require Export MemoryInterface.
From SimpleC.SL Require Import ArrayLib.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma dw_get_pop_other : forall F p q, p <> q ->
 dw_get (dw_pop F p) q = dw_get F q.
Proof.
 induction F as [|[r v] F IH]; intros p q H; simpl; auto.
 destruct (Z.eqb_spec p r); subst; simpl.
 - destruct (Z.eqb_spec q r); [congruence|reflexivity].
 - simpl. destruct (Z.eqb q r); auto.
Qed.
Lemma dw_present_pop_other : forall F p q, p <> q ->
 dw_present F q -> dw_present (dw_pop F p) q.
Proof.
 induction F as [|[r v] F IH]; intros p q Hneq Hin; [inversion Hin|].
 unfold dw_present in *. simpl in *.
 destruct (Z.eqb_spec p r); subst; simpl.
 - destruct (Z.eqb_spec q r); [congruence|]. destruct Hin as [E|Hin]; [inversion E;congruence|assumption].
 - simpl. destruct (Z.eqb_spec q r); subst.
   + left. reflexivity.
   + right.
     apply IH; auto. unfold dw_present. destruct Hin as [E|Hin]; [inversion E;congruence|assumption].
Qed.
Fixpoint dw_span_nat (F : DwROMap) (p : Z) (n : nat) : list fp32 :=
 match n with O=>[] | S k=>dw_get F p :: dw_span_nat F (p+4) k end.
Fixpoint dw_pop_span_nat (F : DwROMap) (p : Z) (n : nat) : DwROMap :=
 match n with O=>F | S k=>dw_pop_span_nat (dw_pop F p) (p+4) k end.
Definition dw_span F p n := dw_span_nat F p (Z.to_nat n).
Definition dw_pop_span F p n := dw_pop_span_nat F p (Z.to_nat n).
Lemma dw_span_nat_pop_away : forall n F p q, p < q ->
 dw_span_nat (dw_pop F p) q n = dw_span_nat F q n.
Proof.
 induction n; intros; simpl; [reflexivity|].
 rewrite dw_get_pop_other by lia. rewrite IHn by lia. reflexivity.
Qed.
Lemma dw_window_pop_tail : forall F p n,
 dw_window F p (Z.of_nat (S n)) ->
 dw_window (dw_pop F p) (p+4) (Z.of_nat n).
Proof.
 intros F p n [Hp [Hn H]]. repeat split; try lia.
 intros i Hi. apply dw_present_pop_other; [lia|].
 replace (p+4+4*i) with (p+4*(i+1)) by lia.
 apply H. lia.
Qed.
(* ArrayLib's split-at-head is used with an explicit shifted base. *)
Lemma float_array_cons : forall p n v L,
 FloatArray.full p (n+1) (v::L) --||--
 (p # Float |-> v) ** FloatArray.full (p+4) n L.
Proof.
 intros. rewrite FloatArray.full_unfold.
 rewrite FloatArray.seg_0_shift.
 unfold FloatArray.full, FloatArray.seg, store_array.
 unfold StoreFloatAsElement.storeA, StoreFloatAsElement.sizeA.
 rewrite sizeof_float. replace (p+0*4) with p by lia.
 replace (p+1*4) with (p+4) by lia.
 replace (n+1-1) with n by lia. split; entailer!.
Qed.
Lemma dw_data_borrow_nat : forall n F p,
 dw_window F p (Z.of_nat n) ->
 dw_data F --||-- FloatArray.full p (Z.of_nat n) (dw_span_nat F p n) **
                  dw_data (dw_pop_span_nat F p n).
Proof.
 induction n as [|n IH]; intros F p Hw; cbn [dw_span_nat dw_pop_span_nat].
 - rewrite FloatArray.full_empty. split; entailer!.
 - assert (Hpresent: dw_present F p).
   { destruct Hw as [_ [_ H]]. replace p with (p+4*0) by lia. apply H; lia. }
   destruct (dw_data_pop F p Hpresent) as [Hout Hin].
   specialize (IH (dw_pop F p) (p+4) (dw_window_pop_tail F p n Hw)).
   rewrite dw_span_nat_pop_away in IH by lia.
   replace (Z.of_nat (S n)) with (Z.of_nat n+1) by lia.
   rewrite float_array_cons. destruct IH as [Hout' Hin'].
   split.
   + sep_apply Hout. sep_apply Hout'. entailer!.
   + sep_apply Hin'. sep_apply Hin. entailer!.
Qed.
Lemma dw_data_borrow : forall F p n, 0<=n -> dw_window F p n ->
 dw_data F --||-- FloatArray.full p n (dw_span F p n) **
                  dw_data (dw_pop_span F p n).
Proof.
 intros F p n Hn H. unfold dw_span,dw_pop_span.
 pose proof (dw_data_borrow_nat (Z.to_nat n) F p) as HB.
 rewrite Z2Nat.id in HB by lia. apply HB. assumption.
Qed.
Print Assumptions dw_data_borrow.

(* The loan carries its validity facts, so a subsequent call need not rediscover
   those facts after replacing scalar aliases such as vl by vf(c_rem). *)
Definition dw_ro_loan (F:DwROMap) (p n:Z) : Assertion :=
 “ 0<=n ” && “ dw_window F p n ” && dw_data(dw_pop_span F p n).
Lemma dw_ro_borrow : forall F p n, 0<=n -> dw_window F p n ->
 dw_data F |-- dw_ro_loan F p n ** FloatArray.full p n (dw_span F p n).
Proof.
 intros. sep_apply(proj1(dw_data_borrow F p n H H0)). unfold dw_ro_loan. entailer!.
Qed.
Lemma dw_ro_return : forall F p n,
 dw_ro_loan F p n ** FloatArray.full p n (dw_span F p n) |-- dw_data F.
Proof.
 intros. unfold dw_ro_loan. Intros.
 sep_apply(proj2(dw_data_borrow F p n H H0)). entailer!.
Qed.
Print Assumptions dw_ro_borrow.
Print Assumptions dw_ro_return.
