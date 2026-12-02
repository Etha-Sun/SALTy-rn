From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import PackedModel VectorModel NeonLib.NeonLib NeonLib.NeonLibFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma defined_float_cells : forall p n L,
 FloatArray.mixed_full p n (some_all L) --||-- FloatArray.full p n L.
Proof.
 intros;unfold some_all;split;[apply FloatArray.mixed_full_to_full|apply FloatArray.full_to_mixed_full].
Qed.
Lemma panel_wf_at : forall mr N K Ps S t,
 domain mr N K Ps S ->0<=t<panel_count N ->panel_wf K (panel_at Ps t).
Proof.
 intros mr N K Ps S t [_ [_ [_ [HL [HW _]]]]] Ht.
 apply Forall_forall with (x:=panel_at Ps t) in HW;[exact HW|].
 unfold panel_at,Znth;apply nth_In;rewrite Zlength_correct in HL;lia.
Qed.
Print Assumptions defined_float_cells.
Print Assumptions panel_wf_at.
