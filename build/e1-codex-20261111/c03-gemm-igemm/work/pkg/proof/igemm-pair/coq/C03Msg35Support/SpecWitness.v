From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From FloatIndirect Require Import InputMapping.
From C03Gemm Require Import GemmModel PackedHeap.
From C03Conditions Require Import Conditions.
Require Import IgemmConditions.
Import ListNotations.
Local Open Scope Z_scope.
Definition witness_blocks := [{|block_base:=4096;block_contents:=[of32 0]|}].
Definition witness_refs := [{|allocation_index:=0;element_offset:=0|}].
Definition witness_entries:list Z :=[4096].
Definition witness_weights:list fp32 := repeat(of32 0)16.
Definition witness_masks:list Z :=[1;1].
Lemma witness_mapping:input_mapping 1 4096 0 witness_entries witness_refs witness_blocks.
Proof.
 split;[reflexivity|intros j Hj;change(0<=j<1)in Hj;assert(j=0)by lia;subst].
 vm_compute;repeat split;try congruence;lia.
Qed.
Lemma witness_packing:packed_wf 1 1 witness_weights witness_masks.
Proof.
 split;[reflexivity|split;[reflexivity|intros g Hg;change(0<=g<2)in Hg;assert(g=0\/g=1)by lia;destruct H as[Hcase|Hcase];subst;vm_compute;intuition congruence]].
Qed.
Lemma witness_conditions:igemm_nan_free 1 1 4096 witness_entries witness_refs witness_blocks witness_weights (of32 3212836864)(of32 1065353216).
Proof.
 split.
 - intros j Hj HZ d Hd;change(0<=d<1)in Hd;change(0<=j<1)in Hj;assert(j=0)by lia;subst;assert(d=0)by lia;subst;vm_compute;reflexivity.
 - unfold row_nan_free;repeat split;try reflexivity.
   + intros d Hd;change(0<=d<1)in Hd;assert(d=0)by lia;subst;vm_compute;reflexivity.
   + intros c d HC HD;change(0<=c<1)in HC;change(0<=d<1)in HD;assert(c=0)by lia;assert(d=0)by lia;subst;vm_compute;reflexivity.
   + intros c d HC HD;change(0<=c<1)in HC;change(0<=d<=1)in HD;assert(c=0)by lia;assert(HDcase:d=0\/d=1)by lia;subst c;destruct HDcase as[Hcase|Hcase];subst;vm_compute;reflexivity.
Qed.
Theorem spec_witness:
 1>0 /\4>=4 /\Z.rem 4 4=0 /\8>=8 /\Z.rem 8 8=0 /\
 8192<>0 /\12288<>0 /\16384<>0 /\20480<>0 /\24576<>0 /\
 8192+8<=18446744073709551615 /\16384+4<=18446744073709551615 /\20480+4<=18446744073709551615 /\
 12288+32*((1+7)÷8)*(1+1)<=18446744073709551615 /\
 Zlength witness_entries=8÷8 /\Zlength witness_refs=8÷8 /\
 input_mapping 1 4096 0 witness_entries witness_refs witness_blocks /\
 packed_wf 1 1 witness_weights witness_masks /\
 igemm_nan_free 1 1 4096 witness_entries witness_refs witness_blocks witness_weights(of32 3212836864)(of32 1065353216).
Proof. repeat first[exact witness_mapping|exact witness_packing|exact witness_conditions|split|vm_compute;intuition congruence|lia|reflexivity]. Qed.
