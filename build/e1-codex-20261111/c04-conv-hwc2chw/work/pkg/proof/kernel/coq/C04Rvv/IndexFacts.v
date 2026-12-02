(* Only the index lanes selected by the next actual vsetvl are retained. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C04Rvv Require Import ActiveFacts VectorLengthFacts.
Local Open Scope Z_scope.
Definition index_prefix vf ow x I :=
 0<ow ->active_eq(vsl_app vf ow) I (fun j=>u32(2*(x+j)-1)).
Lemma index_add_bits : forall x j vl,
 rv_add32(u32(2*(x+j)-1))(2*vl)=u32(2*(x+vl+j)-1).
Proof.
 intros;unfold rv_add32,u32;rewrite Z.add_mod_idemp_l by lia;apply(f_equal(fun z=>z mod 4294967296));ring.
Qed.
Lemma index_initial : forall vmax vf ow I,
 0<vmax ->vsl_ok vmax vf ->0<ow ->
 active_eq vmax I (fun j=>u32(2*j-1)) ->index_prefix vf ow 0 I.
Proof.
 intros vmax vf ow I Hmax HV HO HI Hsame j HJ.
 pose proof (vsl_ok_bounds vmax vf ow Hmax HV HO) as HB.
 unfold vsl_app in *;replace (2*(0+j)-1) with (2*j-1) by ring;apply HI;lia.
Qed.
Lemma index_step : forall vmax vf ow x I T,
 0<vmax ->vsl_ok vmax vf ->0<ow ->index_prefix vf ow x I ->
 index_prefix vf (ow-vsl_app vf ow) (x+vsl_app vf ow)
 (rv_vadd_vx_i32_list(vsl_app vf ow) I (2*vsl_app vf ow)++T).
Proof.
 intros vmax vf ow x I T Hmax HV HO HI Hnext j HJ.
 pose proof (next_selected_length vmax vf ow Hmax HO HV Hnext) as Hbound.
 assert (HJold:0<=j<vsl_app vf ow) by lia.
 unfold rv_vadd_vx_i32_list,vmap1.
 rewrite (active_tail (vsl_app vf ow) _ T j HJold).
 rewrite (HI HO j HJold);apply index_add_bits.
Qed.
Print Assumptions index_add_bits.
Print Assumptions index_initial.
Print Assumptions index_step.
Definition initial_index vmax I :=active_eq vmax I(fun j=>u32(2*j-1)).
