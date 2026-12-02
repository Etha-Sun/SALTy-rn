From Coq Require Import ZArith List Lia.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export HeapWitnessCells CallWitnessValid.
From Dwconv Require Import FastFrame.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition cw_memory(q:Z):mem_var :=
 if q<?368 then
  let v:=if q<?352 then 432 else if q<?360 then 448 else 464 in
  value((v/2^(8*((q-344)mod 8)))mod 256)
 else if q<?480 then mem_of cw_values 368 q
 else if q<?512 then Noninit else mem_of [cex_lo;cex_hi]512 q.
Lemma cw_read_cells : cells cw_memory 368 cw_values.
Proof.
 apply(cells_range cw_values(mem_of cw_values 368)cw_memory 368).
 - intros q Hq. change(368<=q<480)in Hq. unfold cw_memory.
   destruct(Z.ltb_spec q 368);[lia|]. destruct(Z.ltb_spec q 480);[reflexivity|lia].
 - assert(Hbits:Forall(fun f=>0<=bits_of_fp32 f<=4294967295)cw_values)
    by(apply Forall_forall;intros f Hf;pose proof(bits32_range f)as Hb;unfold bits32 in Hb;lia).
   exact(mem_of_cells cw_values 368 ltac:(lia) ltac:(reflexivity) ltac:(vm_compute;intuition congruence) Hbits).
Qed.
Lemma cw_params_cells : cells cw_memory 512 [cex_lo;cex_hi].
Proof.
 apply(cells_range [cex_lo;cex_hi](mem_of [cex_lo;cex_hi]512)cw_memory 512).
 - intros q Hq. change(512<=q<520)in Hq. unfold cw_memory.
   destruct(Z.ltb_spec q 368);[lia|]. destruct(Z.ltb_spec q 480);[lia|].
   destruct(Z.ltb_spec q 512);[lia|reflexivity].
 - assert(Hbits:Forall(fun f=>0<=bits_of_fp32 f<=4294967295)[cex_lo;cex_hi])
    by(apply Forall_forall;intros f Hf;pose proof(bits32_range f)as Hb;unfold bits32 in Hb;lia).
   exact(mem_of_cells [cex_lo;cex_hi]512 ltac:(lia) ltac:(reflexivity) ltac:(vm_compute;intuition congruence) Hbits).
Qed.
Lemma cw_output_memory : forall q,480<=q<512 ->cw_memory q=Noninit.
Proof.
 intros q Hq. unfold cw_memory. destruct(Z.ltb_spec q 368);[lia|].
 destruct(Z.ltb_spec q 480);[lia|]. destruct(Z.ltb_spec q 512);[reflexivity|lia].
Qed.
Lemma cw_pointer_heap : dw_ptr_data cw_P(stt cw_memory 344 368).
Proof.
 cbn[cw_P dw_ptr_data].
 eapply sepcon_rng with(mid:=352);[lia|lia| |].
 { eapply(hw_pointer_bytes cw_memory 344 432 176 1 0 0 0 0 0 0);vm_compute;intuition congruence. }
 eapply sepcon_rng with(mid:=360);[lia|lia| |].
 { eapply(hw_pointer_bytes cw_memory 352 448 192 1 0 0 0 0 0 0);vm_compute;intuition congruence. }
 eapply sepcon_rng with(mid:=368);[lia|lia| |].
 { eapply(hw_pointer_bytes cw_memory 360 464 208 1 0 0 0 0 0 0);vm_compute;intuition congruence. }
 apply emp_stt;reflexivity.
Qed.
Lemma hw_data_app : forall A B,dw_data(A++B) --||-- dw_data A ** dw_data B.
Proof.
 induction A as[|[p v]A IH];intros B;cbn[app dw_data].
 - split;entailer!.
 - destruct(IH B)as[Hf Hb];split;[sep_apply Hf;entailer!|sep_apply Hb;entailer!].
Qed.
Definition cw_sorted_heap : Assertion :=
 dw_ptr_data cw_P ** (dw_data(hw_map 368 cw_values) **
 (dw_output cw_WA cex_O ** (dw_output cw_WB cex_O ** dw_data cw_params))).
Lemma cw_sorted_heap_holds : cw_sorted_heap(stt cw_memory 344 520).
Proof.
 unfold cw_sorted_heap. eapply sepcon_rng with(mid:=368);[lia|lia|exact cw_pointer_heap|].
 eapply sepcon_rng with(mid:=480);[lia|lia| |].
 { change(dw_data(hw_map 368 cw_values)(stt cw_memory 368(368+4*Zlength cw_values))).
   apply hw_data_cells;exact cw_read_cells. }
 eapply sepcon_rng with(mid:=496);[lia|lia| |].
 { change(dw_output(hw_addresses 480 4)(fun _=>None)(stt cw_memory 480(480+4*Z.of_nat 4))).
   apply hw_output_none;[lia|reflexivity|vm_compute;intuition congruence|intros;apply cw_output_memory;lia]. }
 eapply sepcon_rng with(mid:=512);[lia|lia| |].
 { change(dw_output(hw_addresses 496 4)(fun _=>None)(stt cw_memory 496(496+4*Z.of_nat 4))).
   apply hw_output_none;[lia|reflexivity|vm_compute;intuition congruence|intros;apply cw_output_memory;lia]. }
 change(dw_data(hw_map 512[cex_lo;cex_hi])(stt cw_memory 512(512+4*Zlength[cex_lo;cex_hi]))).
 apply hw_data_cells;exact cw_params_cells.
Qed.
Theorem cw_heap_nonempty : exists s:model,
 (dw_data cw_F ** (dw_ptr_data cw_P ** (dw_output cw_WA cex_O ** dw_output cw_WB cex_O)))s.
Proof.
 exists(stt cw_memory 344 520).
 assert(Hperm:cw_sorted_heap |--
  (dw_data(hw_map 368 cw_values)**dw_data cw_params)**
  (dw_ptr_data cw_P ** (dw_output cw_WA cex_O ** dw_output cw_WB cex_O))).
 { unfold cw_sorted_heap;opaque_leaves;sepcon_assoc_change;fast_cancel. }
 assert(Hmerge:((dw_data(hw_map 368 cw_values)**dw_data cw_params)**
  (dw_ptr_data cw_P ** (dw_output cw_WA cex_O ** dw_output cw_WB cex_O)))|--
  dw_data cw_F ** (dw_ptr_data cw_P ** (dw_output cw_WA cex_O ** dw_output cw_WB cex_O))).
 { apply derivable1_sepcon_mono;[exact(proj2(hw_data_app(hw_map 368 cw_values)cw_params))|apply derivable1_refl]. }
 exact(Hmerge _(Hperm _ cw_sorted_heap_holds)).
Qed.
Print Assumptions cw_heap_nonempty.
