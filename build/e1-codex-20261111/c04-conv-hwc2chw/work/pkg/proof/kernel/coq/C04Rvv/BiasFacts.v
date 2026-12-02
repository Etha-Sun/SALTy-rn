(* The original index initializer uses the pinned whole-register bit reinterpretation. *)
From Coq Require Import ZArith List Lia.
From VektoRvv Require Import RvvModel.
From C04Rvv Require Import ActiveFacts IndexFacts.
Local Open Scope Z_scope.
Lemma active_mul : forall n A s T a,active_eq n A a ->
 active_eq n(rv_vmul_vx_i32_list n A s++T)(fun j=>rv_mul32(a j)s).
Proof.
 intros n A s T a HA j HJ;unfold rv_vmul_vx_i32_list,vmap1.
 rewrite(active_tail n _ T j HJ),HA by assumption;reflexivity.
Qed.
Lemma index_initializer_bits : forall j,
 rv_add32(rv_mul32(u32 j)2)(-1)=u32(2*j-1).
Proof.
 intros;unfold rv_add32,rv_mul32,u32.
 rewrite Z.mul_mod_idemp_l,Z.add_mod_idemp_l by lia.
 apply(f_equal(fun z=>z mod 4294967296));ring.
Qed.
Lemma index_initialized : forall n A B C D TA TB TD,
 A=rv_vid_list n++TA ->B=rv_vmul_vx_i32_list n A 2++TB ->C=rv_vreinterpret B ->
 D=rv_vadd_vx_i32_list n C(-1)++TD ->initial_index n D.
Proof.
 intros n A B C D TA TB TD EA EB EC ED;subst;unfold initial_index,rv_vreinterpret.
 intros j HJ;unfold rv_vadd_vx_i32_list,vmap1.
 rewrite(active_tail n _ TD j HJ).
 unfold rv_vmul_vx_i32_list,vmap1;rewrite(active_tail n _ TB j HJ).
 rewrite(active_vid n TA j HJ);apply index_initializer_bits.
Qed.
Print Assumptions active_mul.
Print Assumptions index_initializer_bits.
Print Assumptions index_initialized.
