From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From C29 Require Import ClampSpec ClampMemory NeonFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma c29_merge_slice : forall p lo hi k off nb L,
 0 <= k -> 0 <= off -> 0 <= nb -> off+nb <= 8 -> k+8 <= Zlength L ->
 CharArray.full p (k+off) (c29_out lo hi (k+off) L) **
 CharArray.full (p+k+off) nb (c29_slice lo hi (win_get k 8 L) off nb) |--
 CharArray.full p (k+off+nb) (c29_out lo hi (k+off+nb) L).
Proof.
 intros. rewrite c29_slice_window by lia.
 replace (p+k+off) with (p+(k+off)) by lia.
 apply c29_merge_output;lia.
Qed.
