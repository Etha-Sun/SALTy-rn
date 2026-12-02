(* Legacy pure named-memory witness. The complete typed caller witness is in CallWitnessHeap and the generated caller Witness.v. *)
From Coq Require Import ZArith List Lia.
From Dwconv Require Export SourceFacts.
Require Import VektoRvv.RvvModel.
Import ListNotations. Local Open Scope Z_scope.
Definition cex_F : DwROMap :=
 map(fun i=>(1024+4*Z.of_nat i,fp32_of_bits(witness_data(1024+4*Z.of_nat i))))(seq 0 16) ++
 map(fun i=>(16384+4*Z.of_nat i,fp32_of_bits 0))(seq 0 4) ++
 map(fun i=>(32768+4*Z.of_nat i,fp32_of_bits 3414163456))(seq 0 4) ++
 map(fun i=>(49152+4*Z.of_nat i,fp32_of_bits 1065353216))(seq 0 4).
Definition cex_P : DwPtrMap :=[(256,16384);(264,32768);(272,49152)].
Definition cex_W : list Z :=[4096;4100;4104;4108].
Definition cex_O : DwOutput :=fun _=>None.
Definition cex_lo:=fp32_of_bits 3422552064.
Definition cex_hi:=fp32_of_bits 1275068416.
Lemma cex_A_cell : dw_A_result cex_F cex_P witness_geometry cex_lo cex_hi cex_O 4096=
 Some(fp32_of_bits 0).
Proof. vm_compute;reflexivity. Qed.
Lemma cex_B_cell : forall vf, vf 4=4 ->
 dw_B_result vf cex_F cex_P witness_geometry cex_lo cex_hi cex_O 4096=
 Some(fp32_of_bits 1065353216).
Proof. intros vf H. unfold dw_B_result. change(dw_B_chunks 4 vf cex_F cex_P witness_geometry 0 4 cex_lo cex_hi cex_O 4096=Some(fp32_of_bits 1065353216)). simpl dw_B_chunks.
 rewrite H. vm_compute;reflexivity. Qed.
Theorem cex_source_models_unequal : forall N vf, 4<=N -> vsl_ok N vf ->
 ~dw_cell_related
 (dw_A_result cex_F cex_P witness_geometry cex_lo cex_hi cex_O 4096)
 (dw_B_result vf cex_F cex_P witness_geometry cex_lo cex_hi cex_O 4096).
Proof. intros N vf HN Hv. rewrite cex_A_cell,cex_B_cell by(eapply vsetvl_at_four;eauto).
 unfold dw_cell_related,dw_observe,fp32_eq,fp32_compare,fp32_isNaN.
 vm_compute. intros [H|[H _]];discriminate.
Qed.
Print Assumptions cex_source_models_unequal.

