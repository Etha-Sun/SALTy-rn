(* All arithmetic remains in the pinned intrinsic models. Buffer placement is
   chosen from three fixed disjoint regions; field cells form an arbitrary tail. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Bridge Require Import Cex.
From C04Witness Require Import SymbolicData.
Local Open Scope Z_scope.
Lemma relocated_A_pixel : forall t tail,t=0\/t=65536\/t=131072->
 result_A(data_map t++tail)(t+4096)(t+12288)(t+8192)5 5 1 4 0 1 1 lo25 hi25=0.
Proof. intros t tail[ -> | [ -> | -> ]];vm_compute;reflexivity. Qed.
Lemma relocated_B_pixel : forall t tail,t=0\/t=65536\/t=131072->
 result_B(data_map t++tail)(t+4096)(t+12288)(t+8192)5 5 1 4 0 1 1 lo25 hi25=1065353216.
Proof. intros t tail[ -> | [ -> | -> ]];vm_compute;reflexivity. Qed.
Definition sym_A t a b O :=named_A(read_map t a b)O(t+4096)(t+12288)(t+8192)(t+20480)5 5 1 4 12 36 0 3 lo25 hi25.
Definition sym_B t a b O :=named_B(read_map t a b)O(t+4096)(t+12288)(t+8192)(t+20480)5 5 1 4 12 36 0 3 lo25 hi25.
Lemma sym_A_cell : forall t a b O,t=0\/t=65536\/t=131072->
 sym_A t a b O(t+20480+16)=Some(fp32_of_bits 0).
Proof.
 intros t a b O Ht;unfold sym_A,named_A,final_state.
 replace(t+20480+16-(t+20480))with 16 by ring.
 change(Some(fp32_of_bits(result_A(data_map t++params_map a b)(t+4096)(t+12288)(t+8192)5 5 1 4 0 1 1 lo25 hi25))=Some(fp32_of_bits 0)).
 rewrite relocated_A_pixel by exact Ht;reflexivity.
Qed.
Lemma sym_B_cell : forall t a b O,t=0\/t=65536\/t=131072->
 sym_B t a b O(t+20480+16)=Some(fp32_of_bits 1065353216).
Proof.
 intros t a b O Ht;unfold sym_B,named_B,final_state.
 replace(t+20480+16-(t+20480))with 16 by ring.
 change(Some(fp32_of_bits(result_B(data_map t++params_map a b)(t+4096)(t+12288)(t+8192)5 5 1 4 0 1 1 lo25 hi25))=Some(fp32_of_bits 1065353216)).
 rewrite relocated_B_pixel by exact Ht;reflexivity.
Qed.
Theorem symbolic_outputs_differ : forall t a b O,t=0\/t=65536\/t=131072->
 ~state_related(sym_A t a b O)(sym_B t a b O).
Proof.
 intros t a b O Ht H;specialize(H(t+20480+16));rewrite sym_A_cell,sym_B_cell in H by exact Ht.
 unfold fp_related in H;destruct H as[H|[H _]];vm_compute in H;discriminate.
Qed.
Print Assumptions relocated_A_pixel.
Print Assumptions relocated_B_pixel.
Print Assumptions symbolic_outputs_differ.
