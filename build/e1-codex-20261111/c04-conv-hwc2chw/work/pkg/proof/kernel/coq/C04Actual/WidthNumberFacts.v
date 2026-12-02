(* Round-down identity reused from the historical support proof. *)
From Coq Require Import ZArith ZArith.Zbitwise Lia.
From C04Join Require Import JoinModel.
From C04Actual Require Import ArithmeticTactics.
Local Open Scope Z_scope.
Lemma round_down_four : forall n, c_round_down n 4=n-n mod 4.
Proof.
 intro n; unfold c_round_down;change (Z.land n (Z.lnot 3)=n-n mod 4).
 rewrite <- Z.sub_land_same_l.
 change 3 with (Z.ones 2);rewrite Z.land_ones by lia;reflexivity.
Qed.
Lemma full_width_bytes : forall n, 0<=n -> Z.rem n 4=0 -> 2*n=4*((n+1)/2).
Proof.
 intros n Hn HM;rewrite Z.rem_mod_nonneg in HM by lia.
 pose proof (Z.div_mod n 4 ltac:(lia)) as HE;rewrite HM in HE.
 scalar_arithmetic.
Qed.
Print Assumptions round_down_four.
Print Assumptions full_width_bytes.
