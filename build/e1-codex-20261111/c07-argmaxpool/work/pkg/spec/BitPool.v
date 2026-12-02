From Coq Require Import ZArith Bool List Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import EncodingOrder.
Import ListNotations.
Local Open Scope Z_scope.
Definition cell := (Z*Z)%type.
Definition ordered_gt (a b : Z) : bool :=
 if N.isnan a || N.isnan b then false else N.fkey b <? N.fkey a.
Definition bit_step (old candidate : cell) : cell :=
 if ordered_gt (fst candidate) (fst old)
 then (fst candidate,R.u32 (snd candidate)) else old.
Fixpoint bit_scan (xs : list cell) (old : cell) : cell :=
 match xs with [] => old | x::r => bit_scan r (bit_step old x) end.
Lemma ordered_gt_self : forall x, ordered_gt x x = false.
Proof. intros;unfold ordered_gt;destruct (N.isnan x || N.isnan x); [reflexivity|apply Z.ltb_irrefl]. Qed.
Lemma bit_scan_app : forall xs ys old,
 bit_scan (xs++ys) old = bit_scan ys (bit_scan xs old).
Proof. induction xs;intros;simpl;[reflexivity|apply IHxs]. Qed.
Lemma ordered_gt_trans_reject : forall v old new,
 ordered_gt v old = false -> ordered_gt new old = true -> ordered_gt v new = false.
Proof.
 intros v old new H R. unfold ordered_gt in *.
 destruct (N.isnan v), (N.isnan old), (N.isnan new); cbn in *; try discriminate; try reflexivity.
 apply Z.ltb_ge in H. apply Z.ltb_lt in R. apply Z.ltb_ge. lia.
Qed.
Lemma bit_step_reject : forall v old new,
 ordered_gt v (fst old) = false -> ordered_gt v (fst (bit_step old new)) = false.
Proof.
 intros v [o i] [n j] H; unfold bit_step;cbn.
 destruct (ordered_gt n o) eqn:E;cbn;[eapply ordered_gt_trans_reject;eassumption|assumption].
Qed.
Lemma bit_step_candidate_rejected : forall old new,
 ordered_gt (fst new) (fst (bit_step old new)) = false.
Proof.
 intros [o i] [n j]; unfold bit_step;cbn.
 destruct (ordered_gt n o) eqn:E;cbn;[apply ordered_gt_self|assumption].
Qed.
Lemma bit_scan_reject : forall xs v old,
 ordered_gt v (fst old) = false -> ordered_gt v (fst (bit_scan xs old)) = false.
Proof. induction xs;intros;cbn;[assumption|apply IHxs;apply bit_step_reject;assumption]. Qed.
Lemma bit_scan_contains_reject : forall xs x old,
 In x xs -> ordered_gt (fst x) (fst (bit_scan xs old)) = false.
Proof.
 induction xs as [|a xs IH];intros x old H;cbn in *;[contradiction|].
 destruct H as [->|H];[apply bit_scan_reject;apply bit_step_candidate_rejected|apply IH;assumption].
Qed.
Lemma bit_scan_padding : forall padding v old,
 Forall (fun x => fst x = v) padding -> ordered_gt v (fst old) = false -> bit_scan padding old = old.
Proof.
 intros padding v old H;revert old;induction H as [|[x j] xs Hx Hxs IH];intros old Hr;cbn;[reflexivity|].
 unfold bit_step;cbn in Hx|-*. rewrite Hx,Hr. apply IH;assumption.
Qed.
Theorem tile_padding_irrelevant : forall xs padding x old,
 In x xs -> Forall (fun y => fst y = fst x) padding ->
 bit_scan (xs++padding) old = bit_scan xs old.
Proof. intros;rewrite bit_scan_app;apply bit_scan_padding with (v:=fst x);[assumption|apply bit_scan_contains_reject;assumption]. Qed.

Lemma shared_neon_mask : forall a b,
 N.nl_fcgt a b = if ordered_gt a b then 4294967295 else 0.
Proof. intros;unfold N.nl_fcgt,ordered_gt;destruct (N.isnan a || N.isnan b);reflexivity. Qed.
Lemma shared_rvv_mask : forall a b,
 0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
 R.rv_fgt a b = if ordered_gt a b then 1 else 0.
Proof.
 intros a b Ha Hb. pose proof (shared_gt_bits a b Ha Hb) as H.
 rewrite shared_neon_mask in H. destruct (ordered_gt a b);lia.
Qed.
Lemma bsl32_zero : forall a b, 0 <= b < 4294967296 -> N.nl_bsl32 0 a b = b.
Proof.
 intros a b H. unfold N.nl_bsl32.
 rewrite Z.land_0_l,Z.lxor_0_l,Z.lor_0_l,Z.land_comm.
 change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
 change (2^32) with 4294967296. apply Z.mod_small;assumption.
Qed.
Lemma bsl32_ones : forall a b, 0 <= a < 4294967296 -> N.nl_bsl32 4294967295 a b = a.
Proof.
 intros a b H. unfold N.nl_bsl32. rewrite Z.lxor_nilpotent,Z.land_0_l,Z.lor_0_r,Z.land_comm.
 change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
 change (2^32) with 4294967296. apply Z.mod_small;assumption.
Qed.
Definition neon_bit_step (old candidate : cell) : cell :=
 let mask := N.nl_fcgt (fst candidate) (fst old) in
 (N.nl_bsl32 mask (fst candidate) (fst old),N.nl_bsl32 mask (R.u32 (snd candidate)) (snd old)).
Definition rvv_bit_step (old candidate : cell) : cell :=
 let mask := R.rv_fgt (fst candidate) (fst old) in
 (if mask =? 0 then fst old else fst candidate,
  if mask =? 0 then snd old else R.u32 (snd candidate)).
Definition cell_valid (v : cell) : Prop := 0 <= fst v < 4294967296 /\ 0 <= snd v < 4294967296.
Theorem neon_bit_step_correct : forall old candidate,
 cell_valid old -> 0 <= fst candidate < 4294967296 -> neon_bit_step old candidate = bit_step old candidate.
Proof.
 intros [o i] [x j] [Ho Hi] Hx. unfold neon_bit_step,bit_step;cbn in *.
 rewrite shared_neon_mask. destruct (ordered_gt x o);cbv beta iota zeta.
 - rewrite !bsl32_ones;try reflexivity;try assumption;unfold R.u32;apply Z.mod_pos_bound;lia.
 - rewrite !bsl32_zero;assumption||reflexivity.
Qed.
Theorem rvv_bit_step_correct : forall old candidate,
 0 <= fst old < 4294967296 -> 0 <= fst candidate < 4294967296 -> rvv_bit_step old candidate = bit_step old candidate.
Proof.
 intros [o i] [x j] Ho Hx. unfold rvv_bit_step,bit_step;cbn in *.
 rewrite shared_rvv_mask by assumption. destruct (ordered_gt x o);reflexivity.
Qed.
Lemma bit_step_valid : forall old candidate,
 cell_valid old -> 0 <= fst candidate < 4294967296 -> cell_valid (bit_step old candidate).
Proof.
 intros [o i] [x j] [Ho Hi] Hx;unfold bit_step,cell_valid;cbn in *.
 destruct (ordered_gt x o);cbn;split;try assumption;unfold R.u32;apply Z.mod_pos_bound;lia.
Qed.

Definition pad_chunk (base : Z) (xs : list cell) : list cell :=
 xs ++ map (fun j => (fst (hd (0,0) xs),base+Z.of_nat j)) (seq (length xs) (9-length xs)).
Fixpoint neon_tile_scan (fuel : nat) (xs : list cell) (base : Z) (old : cell) : cell :=
 match fuel,xs with
 | O,_ => old
 | _,[] => old
 | S f,_ => neon_tile_scan f (skipn 9 xs) (base+9) (bit_scan (pad_chunk base (firstn 9 xs)) old)
 end.
Lemma pad_chunk_correct : forall base a xs old,
 bit_scan (pad_chunk base (a::xs)) old = bit_scan (a::xs) old.
Proof.
 intros;unfold pad_chunk. apply tile_padding_irrelevant with (x:=a);[left;reflexivity|].
 apply Forall_forall;intros x H. apply in_map_iff in H. destruct H as [j [<- H]]. reflexivity.
Qed.
Lemma firstn_skipn_scan : forall n xs old,
 bit_scan (skipn n xs) (bit_scan (firstn n xs) old) = bit_scan xs old.
Proof. intros;rewrite <- bit_scan_app, firstn_skipn;reflexivity. Qed.
Theorem neon_tile_scan_correct : forall fuel xs base old,
 (length xs <= 9*fuel)%nat -> neon_tile_scan fuel xs base old = bit_scan xs old.
Proof.
 induction fuel as [|fuel IH];intros xs base old H.
 - destruct xs;[reflexivity|cbn in H;lia].
 - destruct xs as [|a xs];[reflexivity|].
   change (neon_tile_scan fuel (skipn 9 (a::xs)) (base+9)
      (bit_scan (pad_chunk base (a::firstn 8 xs)) old) = bit_scan (a::xs) old).
   rewrite pad_chunk_correct. rewrite IH by (rewrite length_skipn;cbn in H|-*;lia).
   change (bit_scan (skipn 9 (a::xs)) (bit_scan (firstn 9 (a::xs)) old) = bit_scan (a::xs) old).
   apply firstn_skipn_scan.
Qed.
Fixpoint rvv_pair_scan (xs : list cell) (old : cell) : cell :=
 match xs with []=>old | a::rest =>
   match rest with []=>bit_step old a | b::more=>rvv_pair_scan more (bit_step (bit_step old a) b) end
 end.
Theorem rvv_pair_scan_correct : forall xs old, rvv_pair_scan xs old = bit_scan xs old.
Proof.
 fix IH 1. intros xs old;destruct xs as [|a rest];[reflexivity|].
 destruct rest as [|b more];[reflexivity|]. cbn [rvv_pair_scan bit_scan]. apply IH.
Qed.
Definition initial_cell (x : cell) : cell := (fst x,R.u32 (snd x)).
Definition pool_scan (xs : list cell) : cell :=
 match xs with []=>(0,0) |x::rest=>bit_scan rest (initial_cell x) end.
Definition neon_pool_scan (fuel : nat) (xs : list cell) : cell :=
 match xs with []=>(0,0) |x::_=>neon_tile_scan fuel xs 0 (initial_cell x) end.
Definition rvv_pool_scan (xs : list cell) : cell :=
 match xs with []=>(0,0) |x::rest=>rvv_pair_scan rest (initial_cell x) end.
Lemma first_cell_no_update : forall x, bit_step (initial_cell x) x = initial_cell x.
Proof. intros [v i];unfold bit_step,initial_cell;cbn [fst snd];rewrite ordered_gt_self;reflexivity. Qed.
Theorem neon_pool_scan_correct : forall fuel xs,
 (length xs <= 9*fuel)%nat -> neon_pool_scan fuel xs = pool_scan xs.
Proof.
 intros fuel [|x xs] H;[reflexivity|].
 unfold neon_pool_scan. rewrite neon_tile_scan_correct by assumption.
 change (bit_scan xs (bit_step (initial_cell x) x) = bit_scan xs (initial_cell x)).
 rewrite first_cell_no_update;reflexivity.
Qed.
Theorem rvv_pool_scan_correct : forall xs, rvv_pool_scan xs = pool_scan xs.
Proof. intros [|x xs];[reflexivity|apply rvv_pair_scan_correct]. Qed.
Theorem both_pool_schedules : forall fuel xs,
 (length xs <= 9*fuel)%nat -> neon_pool_scan fuel xs = rvv_pool_scan xs.
Proof. intros;rewrite neon_pool_scan_correct by assumption;rewrite rvv_pool_scan_correct;reflexivity. Qed.
