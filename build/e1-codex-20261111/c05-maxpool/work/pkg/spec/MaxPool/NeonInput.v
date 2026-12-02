(* Exact four-lane views borrowed sequentially from possibly aliased inputs. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Export MixedInput InputDomain MemoryWindows ReadCell.
Import Snaive_C_Rules64.
From NeonLib Require Import NeonLib.
Local Open Scope Z_scope. Local Open Scope sac.
Definition mp_input_cells4 F p := mp_input_cells F p 4.
Definition mp_input_rest4 F U p :=
 mp_input_buffer (mp_fpop_window F p 4) (mp_input_upop F U p 4).
Definition mp_values4 F p := mp_values_n F p 4.
Lemma mp_input_array4 : forall F U p,
 mp_mixed_window F U p 4 ->
 mp_input_buffer F U --||--
 FloatArray.mixed_full p 4 (mp_input_cells4 F p)**mp_input_rest4 F U p.
Proof. intros F U p H;apply(mp_input_buffer_window_array 4 F U p H). Qed.
Lemma mp_lookup_present : forall F p,
 mp_present F p -> mp_lookup F p=Some(mp_get F p).
Proof.
 intros F p H;destruct(mp_lookup F p)as[v|]eqn:E.
 - rewrite(mp_lookup_some F p v E);reflexivity.
 - exfalso;apply(mp_lookup_none_not_present F p E);exact H.
Qed.
Lemma mp_input_cells4_known : forall F p,
 mp_window F p 4 ->mp_input_cells4 F p=map (@Some fp32)(mp_values4 F p).
Proof.
 intros F p [_ [_ H]];unfold mp_input_cells4,mp_values4;cbn[mp_input_cells mp_values_n].
 assert (H0:mp_present F p) by (replace p with(p+4*0)by lia;apply H;lia).
 assert (H1:mp_present F(p+4)) by (apply(H 1);lia).
 assert (H2:mp_present F(p+4+4)) by (replace(p+4+4)with(p+4*2)by lia;apply H;lia).
 assert (H3:mp_present F(p+4+4+4)) by (replace(p+4+4+4)with(p+4*3)by lia;apply H;lia).
 rewrite !(mp_lookup_present F) by assumption;reflexivity.
Qed.
