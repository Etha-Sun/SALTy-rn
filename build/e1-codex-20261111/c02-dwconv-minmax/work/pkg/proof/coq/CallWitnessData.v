From Coq Require Import ZArith List Lia.
From VektoRvv Require Import RvvModel.
From Dwconv Require Import Schedules.
From Dwconv Require Export SourceWitness SourceWitnessValid.
Import ListNotations. Local Open Scope Z_scope.
Fixpoint hw_map(p:Z)(xs:list fp32):DwROMap :=
 match xs with []=>[]|x::xs=>(p,x)::hw_map(p+4)xs end.
Fixpoint hw_addresses(p:Z)(n:nat):list Z :=
 match n with O=>[]|S n=>p::hw_addresses(p+4)n end.
Definition cw_bits := repeat 1266679808 4 ++ repeat 0 4 ++ repeat 1065353216 8 ++
 repeat 0 4 ++ repeat 3414163456 4 ++ repeat 1065353216 4.
Definition cw_values := map fp32_of_bits cw_bits.
Definition cw_params := hw_map 512 [cex_lo;cex_hi].
Definition cw_F := hw_map 368 cw_values ++ cw_params.
Definition cw_P : DwPtrMap := [(344,432);(352,448);(360,464)].
Definition cw_WA := hw_addresses 480 4.
Definition cw_WB := hw_addresses 496 4.
Definition cw_geometry(out:Z) := geometry 4 1 344 368 out 24 0 0 0 0.
Definition cw_DA := cw_geometry 480.
Definition cw_DB := cw_geometry 496.
Lemma cw_A_cell : dw_A_result cw_F cw_P cw_DA cex_lo cex_hi cex_O 480=Some(fp32_of_bits 0).
Proof. vm_compute;reflexivity. Qed.
Lemma cw_B_cell : forall vf,vf 4=4 ->
 dw_B_result vf cw_F cw_P cw_DB cex_lo cex_hi cex_O 496=Some(fp32_of_bits 1065353216).
Proof.
 intros vf Hv. unfold dw_B_result.
 change(dw_B_chunks 4 vf cw_F cw_P cw_DB 0 4 cex_lo cex_hi cex_O 496=Some(fp32_of_bits 1065353216)).
 cbn[dw_B_chunks]. rewrite Hv. vm_compute;reflexivity.
Qed.
Theorem cw_model_inequivalence : forall N vf,4<=N ->vsl_ok N vf ->
 ~dw_cell_related(dw_A_result cw_F cw_P cw_DA cex_lo cex_hi cex_O 480)
 (dw_B_result vf cw_F cw_P cw_DB cex_lo cex_hi cex_O 496).
Proof.
 intros N vf HN Hv. rewrite cw_A_cell,cw_B_cell by(eapply vsetvl_at_four;eauto).
 unfold dw_cell_related,dw_observe,fp32_eq,fp32_compare,fp32_isNaN.
 vm_compute. intros[H|[H _]];discriminate.
Qed.
Print Assumptions cw_model_inequivalence.
