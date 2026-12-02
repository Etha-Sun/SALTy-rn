(* Concrete nonempty public call geometry, including four readable input cells
   and four writable output cells. Pure witness in the W22 template's sense;
   actual allocated C calls are independently exercised by the native gate. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Import C031 C017 KernelState ProgramModel.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Definition witness_F:MPFloatMap:=
 [(4096,of32 1065353216);(4100,of32 0);(4104,of32 0);(4108,of32 0);
 (1024,of32 4286578688);(1028,of32 2139095040)].
Definition witness_PT:MPPtrMap:=[(8192,4096)].
Definition witness_W:list Z:=[16384;16388;16392;16396].
Lemma witness_words:mp_word64 1/\mp_word64 8192/\mp_word64 16384/\mp_word64 1024.
Proof. unfold mp_word64;lia. Qed.
Lemma witness_params:mp_params_present witness_F 1024 1028(of32 4286578688)(of32 2139095040).
Proof. vm_compute;tauto. Qed.
Lemma witness_geometry:
 mp_geometry_any witness_F [] witness_PT witness_W 1 1 1 8192 0 0 8 16384 4.
Proof.
 split.
 - unfold witness_W;repeat constructor;cbn;intuition congruence.
 - intros pixel Hp;assert(pixel=0)by lia;subst pixel.
 change(mp_pixel_readable_any witness_F [] witness_PT 8192 0 1 1/\mp_write_window witness_W 16384 4).
 split.
 + split.
 * split;[lia|];split;[change(0<=1);lia|].
 intros j Hj;change(0<=j<1)in Hj;assert(j=0)by lia;subst;vm_compute;auto.
 * intros i Hi;change(0<=i<1)in Hi;assert(i=0)by lia;subst i.
 change(mp_window witness_F 4096 1/\forall j,1<=j<4->mp_readable_cell witness_F [](4096+4*j)).
 split.
 -- split;[lia|];split;[lia|];intros j Hj;assert(j=0)by lia;subst;vm_compute;auto.
 -- intros j Hj;assert(j=1\/j=2\/j=3)by lia;destruct H as[H|[H|H]];subst j;left;vm_compute;auto.
 + split;[lia|];split;[lia|];intros j Hj;assert(j=0\/j=1\/j=2\/j=3)by lia;destruct H as[H|[H|[H|H]]];subst j;vm_compute;auto.
Qed.
Lemma witness_c031:
 mp_c031_geometry witness_PT 1 1 1 8192 0 0 8 16384 4.
Proof.
 split;[intros pixel Hp;unfold mp_c031_add;lia|];split.
 - intros pixel row Hp Hr;change(0<=row<1)in Hr;assert(pixel=0/\row=0)by lia;destruct H;subst pixel row;unfold mp_c031_add;change(0<=4096/\0<=4/\4096+4<=18446744073709551615);lia.
 - intros pixel Hp;assert(pixel=0)by lia;subst;unfold mp_c031_add;change(0<=8192/\0<=8*1/\8192+8*1<=18446744073709551615);lia.
Qed.
Lemma witness_result:bits32(mp_result_lane witness_F witness_PT 8192 0 1 0(of32 4286578688)(of32 2139095040))=1065353216.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions witness_words.
Print Assumptions witness_params.
Print Assumptions witness_geometry.
Print Assumptions witness_c031.
Print Assumptions witness_result.

Lemma witness_c017:
 mp_c017 witness_F witness_PT 1 1 1 8192 0 0 8 (of32 4286578688)(of32 2139095040).
Proof.
 split;[vm_compute;reflexivity|];split;[vm_compute;reflexivity|].
 intros pixel row channel Hp Hr Hc.
 change(0<=row<1)in Hr;assert(pixel=0/\row=0/\channel=0)by lia.
 destruct H as[-> [-> ->]];vm_compute;reflexivity.
Qed.
Print Assumptions witness_c017.
