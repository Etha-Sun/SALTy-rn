(* The duplicated clamp read uses the public read-only map value. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
Local Open Scope Z_scope.
Lemma duplicate_snapshot : forall F p v,
 bits32(get F p)=bits32 v ->
 n_vld1q_dup_f32(win_get 0 1(snapshot F p 1))=n_vmovq_n_f32 v.
Proof. intros;change (rep 4 (bits32(get F p))=rep 4 (bits32 v));rewrite H;reflexivity. Qed.
Print Assumptions duplicate_snapshot.
