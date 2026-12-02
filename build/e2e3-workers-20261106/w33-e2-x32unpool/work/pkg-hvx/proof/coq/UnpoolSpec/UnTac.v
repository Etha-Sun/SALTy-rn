(* Generic proof tactics for the verification conditions of the x32-unpool units. *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
Require Import UnpoolSpec.UnpoolSpec.
Local Open Scope Z_scope.
Local Open Scope sac.

(* the vsetvl contract gives n = vsl_app vf c with vsl_ok N vf: n <= N *)
Lemma vsl_le : forall N vf a n, vsl_ok N vf -> n = vsl_app vf a -> 1 <= n -> n <= a -> n <= N.
Proof.
  intros N vf a n H Hn H1 H2.
  assert (Ha : 0 < a) by lia.
  pose proof (H a Ha) as R.
  unfold vsl_app in Hn. rewrite Hn.
  unfold vsetvl_rel in R. lia.
Qed.

Ltac vc_vsl :=
  match goal with
  | H1 : vsl_ok ?N ?vf, H2 : ?n = vsl_app ?vf ?a, H3 : 1 <= ?n, H4 : ?n <= ?a |- ?n <= ?N =>
      exact (vsl_le N vf a n H1 H2 H3 H4)
  end.

(* the tail of the SSE2 fill: c in 1..3, the bit tests c & 2 / c & 1 *)
Lemma land2_ge : forall c, 0 <= c -> c < 4 -> Z.land c 2 <> 0 -> 2 <= c.
Proof.
  intros c H0 H1 H2.
  assert (Hc : c = 0 \/ c = 1 \/ c = 2 \/ c = 3) by lia.
  destruct Hc as [E|[E|[E|E]]]; subst; simpl in H2; lia.
Qed.

Ltac vc_land2 :=
  match goal with
  | H : Z.land ?c 2 <> 0 |- 2 <= ?c => apply (land2_ge c ltac:(lia) ltac:(lia) H)
  end.

(* close as many of the remaining goals as possible, always working on the first goal *)
Ltac vc_loop := repeat (first [ solve [ repeat split; lia ] | solve [ vc_vsl ] | solve [ vc_land2 ] | solve [ cancel ] ]).

(* element i of a pointer table: its store and the rest of the table *)
Lemma ptr_at : forall p i n l, 0 <= i < n ->
  PtrArray.full p n l |-- (p + i * ptr_size_Z) # Ptr |-> Znth i l 0 ** PtrArray.missing_i p i 0 n l.
Proof.
  intros p i n l H.
  pose proof (PtrArray.full_split_to_missing_i p i n l 0 H) as M.
  unfold StorePtrAsElement.storeA in M.
  exact M.
Qed.

(* the head / indexed read of a pointer table (the VC asks for  store * missing_i ) *)
Ltac vc_ptr :=
  match goal with
  | |- context [PtrArray.missing_i ?p ?i 0 ?n ?l] =>
      sep_apply_l_atomic (ptr_at p i n l);
      [ dump_pre_spatial; lia | idtac ]
  end.

(* hide the (large) lists from the arithmetic tactics *)
Ltac gen_lists := repeat (match goal with |- context [UIntArray.full _ _ ?l] => assert_fails (is_var l); let v := fresh "gl" in generalize l; intro v end).
