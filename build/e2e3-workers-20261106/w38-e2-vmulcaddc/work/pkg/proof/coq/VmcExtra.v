(* VmcExtra: small lemmas added for the head-invariant (R58) units *)
From Coq Require Import ZArith List Lia.
Require Import Vmc.VmcSpec.
Local Open Scope Z_scope.

Lemma vdivs_zero : forall b, vdivs 0 b = 0.
Proof. intro b. unfold vdivs. destruct (Z.eq_dec b 0) as [->|H]; [reflexivity | apply Z.div_0_l; exact H]. Qed.
