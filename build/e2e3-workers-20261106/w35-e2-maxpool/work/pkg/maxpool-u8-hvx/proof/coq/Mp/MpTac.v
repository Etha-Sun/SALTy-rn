(* Generic proof tactics for the verification conditions of the maxpool RVV units. *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2.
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

(* close as many of the remaining goals as possible, always working on the first goal *)
Ltac vc_loop := repeat (first [ solve [ repeat split; lia ] | solve [ vc_vsl ] | solve [ cancel ] ]).

Lemma sub3 : forall a c : Z, a - (a - (a - c)) = a - c.
Proof. intros. lia. Qed.
Ltac vc_sub3 := try (repeat rewrite sub3).
