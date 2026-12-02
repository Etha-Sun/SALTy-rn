(* UNCHECKED diagnostic candidate; excluded from the accepted dependency DAG. *)
(* Concrete named-memory witness, independent of unfinished C VC modules. *)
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

Lemma cex_address_present : forall F p, In p(map fst F) -> dw_present F p.
Proof.
 induction F as[|[q v] F IH];intros p H;[inversion H|].
 unfold dw_present in *. cbn in *.
 destruct(Z.eqb_spec p q)as[->|Hn].
 - left;reflexivity.
 - right. apply IH. destruct H as[H|H];[congruence|assumption].
Qed.
Ltac cex_membership := first[
 apply cex_address_present;cbn[cex_F map seq app fst];vm_compute;tauto
 |vm_compute;intuition congruence].
Lemma cex_valid : dw_valid cex_F cex_P cex_W witness_geometry.
Proof.
 unfold dw_valid. split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|]. split.
 - change(dw_window cex_F 1024 16).
   unfold dw_window. split;[lia|]. split;[lia|]. intros i Hi.
destruct(Z.eq_dec i 0)as[->|H0];[cex_membership|].
destruct(Z.eq_dec i 1)as[->|H1];[cex_membership|].
destruct(Z.eq_dec i 2)as[->|H2];[cex_membership|].
destruct(Z.eq_dec i 3)as[->|H3];[cex_membership|].
destruct(Z.eq_dec i 4)as[->|H4];[cex_membership|].
destruct(Z.eq_dec i 5)as[->|H5];[cex_membership|].
destruct(Z.eq_dec i 6)as[->|H6];[cex_membership|].
destruct(Z.eq_dec i 7)as[->|H7];[cex_membership|].
destruct(Z.eq_dec i 8)as[->|H8];[cex_membership|].
destruct(Z.eq_dec i 9)as[->|H9];[cex_membership|].
destruct(Z.eq_dec i 10)as[->|H10];[cex_membership|].
destruct(Z.eq_dec i 11)as[->|H11];[cex_membership|].
destruct(Z.eq_dec i 12)as[->|H12];[cex_membership|].
destruct(Z.eq_dec i 13)as[->|H13];[cex_membership|].
destruct(Z.eq_dec i 14)as[->|H14];[cex_membership|].
destruct(Z.eq_dec i 15)as[->|H15];[cex_membership|].
lia.
 - intros pixel Hp. change(0<=pixel<1)in Hp. assert(pixel=0)by lia;subst pixel.
   split.
   + change(dw_ptr_window cex_P 256 3). unfold dw_ptr_window.
     split;[lia|]. split;[lia|]. intros i Hi.
destruct(Z.eq_dec i 0)as[->|H0];[cex_membership|].
destruct(Z.eq_dec i 1)as[->|H1];[cex_membership|].
destruct(Z.eq_dec i 2)as[->|H2];[cex_membership|].
lia.
   + split.
     * intros t Ht. assert(t=0 \/ t=1 \/ t=2)by lia.
       destruct H as[H|[H|H]];subst t.
       all: (split;[vm_compute;discriminate|];
         first[change(dw_window cex_F 16384 4)|change(dw_window cex_F 32768 4)|change(dw_window cex_F 49152 4)];unfold dw_window;
         split;[lia|];split;[lia|];intros i Hi).
       all: (destruct(Z.eq_dec i 0)as[->|H0];[solve[cex_membership]|];destruct(Z.eq_dec i 1)as[->|H1];[solve[cex_membership]|];destruct(Z.eq_dec i 2)as[->|H2];[solve[cex_membership]|];destruct(Z.eq_dec i 3)as[->|H3];[solve[cex_membership]|];lia).
     * change(dw_write_window cex_W 4096 4). unfold dw_write_window.
       split;[lia|]. split;[lia|]. intros i Hi.
destruct(Z.eq_dec i 0)as[->|H0];[cex_membership|].
destruct(Z.eq_dec i 1)as[->|H1];[cex_membership|].
destruct(Z.eq_dec i 2)as[->|H2];[cex_membership|].
destruct(Z.eq_dec i 3)as[->|H3];[cex_membership|].
lia.
Qed.
Print Assumptions cex_valid.
