From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel RvvNan.
From C22 Require Import Model.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition same_bits (a b : fp32) : Prop := a=b.
Definition singleton32 (c : fp32) : list fp32 := c::nil.
Definition outputs_related (n : Z) (L R : list fp32) : Prop :=
 Zlength L = n /\ Zlength R = n /\ forall i, 0 <= i < n ->
 nan_eqv (bits32 (Znth i L (of32 0))) (bits32 (Znth i R (of32 0))).
Lemma related_outputs : forall n X b Y, 0 <= n -> mul_related n X b Y ->
 outputs_related n Y (mul_values n X b).
Proof.
 intros n X b Y Hn [HY HP]. split; [exact HY|]. split;[apply mul_values_length;assumption|].
 intros i Hi. unfold mul_values. rewrite Znth_vgen by lia.
 rewrite bits32_of32 by (unfold rv_fmul;apply bits32_range). apply HP;assumption.
Qed.
Lemma scalar_to_array : forall p c,
 p # Float |-> c |-- FloatArray.full p 1 (c::nil).
Proof.
 intros. rewrite FloatArray.full_unfold. rewrite FloatArray.seg_empty.
 unfold StoreFloatAsElement.storeA. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size].
 replace (p+0*4) with p by lia. entailer!.
Qed.
Lemma array_to_scalar : forall p B d,
 FloatArray.full p 1 B |-- p # Float |-> Znth 0 B d.
Proof.
 intros. prop_apply FloatArray.full_Zlength. Intros_p HB.
 destruct B as [|b tail];[change (0=1) in HB;lia|].
 destruct tail as [|c tail]; [|rewrite !Zlength_cons in HB;pose proof (Zlength_nonneg tail);lia].
 rewrite FloatArray.full_unfold, FloatArray.seg_empty.
 unfold StoreFloatAsElement.storeA. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size].
 change (Znth 0 (b::nil) d) with b. replace (p+0*4) with p by lia. entailer!.
Qed.
