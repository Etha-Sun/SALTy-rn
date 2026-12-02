From Coq Require Import ZArith List Lia.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export CallWitnessData.
From Dwconv Require Import Schedules.
From Dwconv Require Import PairObservation.
Local Open Scope Z_scope.
Lemma cw_zero_one_separate : forall x y,
 dw_observe x(fp32_of_bits 0) ->dw_observe y(fp32_of_bits 1065353216) ->~dw_observe x y.
Proof.
 intros x y Hx Hy Hxy.
 destruct x as[sx|sx|sx payload Vp|sx mx ex Vx].
 all: try solve[destruct sx;vm_compute in Hx;intuition discriminate].
 destruct y as[sy|sy|sy payload Vy|sy my ey Vy].
 all: destruct sx,sy;first[solve[vm_compute in Hxy;intuition discriminate]|solve[vm_compute in Hy;intuition discriminate]].
Qed.
Definition cw_outputs_related(A B:DwOutput):Prop :=
 dw_cell_related(A 480)(B 496).
Theorem cw_contracts_force_inequivalence : forall N vf A B,
 4<=N ->vsl_ok N vf ->
 dw_result_related cw_WA cw_DA cex_O(dw_A_result cw_F cw_P cw_DA cex_lo cex_hi cex_O)A ->
 dw_result_related cw_WB cw_DB cex_O(dw_B_result vf cw_F cw_P cw_DB cex_lo cex_hi cex_O)B ->
 ~cw_outputs_related A B.
Proof.
 intros N vf A B HN Hv[HA HFA][HB HFB] Hrel.
 specialize(HA 480 ltac:(cbn[cw_WA hw_addresses];left;reflexivity)).
 specialize(HB 496 ltac:(cbn[cw_WB hw_addresses];left;reflexivity)).
 rewrite cw_A_cell in HA. rewrite cw_B_cell in HB by(eapply vsetvl_at_four;eauto).
 unfold dw_cell_related in HA,HB. unfold cw_outputs_related in Hrel.
 destruct(A 480)as[a|];[|contradiction]. destruct(B 496)as[b|];[|contradiction].
 exact(cw_zero_one_separate a b HA HB Hrel).
Qed.
Print Assumptions cw_contracts_force_inequivalence.
Theorem cw_public_claim_refuted : forall N vf A B,
 4<=N ->vsl_ok N vf ->
 dw_result_related cw_WA cw_DA cex_O(dw_A_result cw_F cw_P cw_DA cex_lo cex_hi cex_O)A ->
 dw_result_related cw_WB cw_DB cex_O(dw_B_result vf cw_F cw_P cw_DB cex_lo cex_hi cex_O)B ->
 ~dw_pair_observed cw_DA cw_DB A B.
Proof.
 intros N vf A B HN Hv HA HB Hobs.
 apply(cw_contracts_force_inequivalence N vf A B HN Hv HA HB).
 exact(Hobs 0 0 ltac:(vm_compute;intuition congruence) ltac:(vm_compute;intuition congruence)).
Qed.
Print Assumptions cw_public_claim_refuted.
