From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From C34 Require Import NeonLane NeonLists.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma merge_output : forall p k n Y B,
 0 <= k -> 0 <= n ->
 FloatArray.full p k Y ** FloatArray.full (p+k*4) n B
 |-- FloatArray.full p (k+n) (Y++B).
Proof.
 intros p k n Y B Hk Hn.
 pose proof (FloatArray.full_merge_to_full p k (k+n) Y B ltac:(lia)) as H.
 replace (k+n-k) with n in H by lia. exact H.
Qed.
Lemma append_neon_heap : forall p k n X zp sc Y B,
 0 <= k -> 0 <= n -> cvt_neon_rel k X zp sc Y -> neon_chunk k n X zp sc B ->
 FloatArray.full p k Y ** FloatArray.full (p+k*4) n B
 |-- EX (Zs : list fp32), “ cvt_neon_rel (k+n) X zp sc Zs ” && FloatArray.full p (k+n) Zs.
Proof.
 intros p k n X zp sc Y B Hk Hn HY HB.
 sep_apply (merge_output p k n Y B Hk Hn).
 Exists (Y++B). entailer!. apply neon_values_append; assumption.
Qed.
Print Assumptions merge_output.
Print Assumptions append_neon_heap.
Lemma merge_output_q : forall p q k n Y B,
 0 <= k -> 0 <= n -> q=p+k*4 ->
 FloatArray.full p k Y ** FloatArray.full q n B
 |-- FloatArray.full p (k+n) (Y++B).
Proof. intros; subst q; apply merge_output; assumption. Qed.
Print Assumptions merge_output_q.
