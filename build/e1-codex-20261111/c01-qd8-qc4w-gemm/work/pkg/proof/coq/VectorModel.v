From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Export PackedModel PrefetchSchedule StridedOutput.
From QC4W Require Export NibbleModel.
Require Import VektoRvv.RvvModel.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.
Local Open Scope Z_scope.
Definition min_vf cap avl :=Z.min cap avl.
Lemma min_vf_ok : forall cap,0<cap ->VektoRvv.RvvModel.vsl_ok cap (min_vf cap).
Proof.
 intros cap Hc a Ha;unfold min_vf,VektoRvv.RvvModel.vsetvl_rel.
 destruct (Z_le_dec a cap).
 - left;split;[assumption|apply Z.min_r;assumption].
 - destruct (Z_lt_dec a (2*cap)).
   + right;left;rewrite Z.min_l by lia;repeat split;lia.
   + right;right;rewrite Z.min_l by lia;split;lia.
Qed.
Definition tile_done N nc := (N-nc+15)/16.
Definition written_prefix t N stride V O :=output_prefix (Z.to_nat t) N stride V O.
Definition vacc_model depth vl p zp A :=VektoRvv.RvvModel.vgen vl
 (fun j=>acc_prefix depth p zp j A).
Definition wb_model K depth vl p :=VektoRvv.RvvModel.vgen vl
 (fun j=>VektoRvv.RvvModel.u8
   (Znth (16*loaded_pair (QC4W.NibbleModel.rounded_depth K) depth+j) (weights p) 0)).
Definition packed_frame2 K wb Ps t :=
 packed K wb (firstn (Z.to_nat t) Ps) **
 packed K (wb+(t+2)*QC4W.NibbleModel.panel_bytes K) (skipn (S(S(Z.to_nat t))) Ps).
Print Assumptions min_vf_ok.

Definition reference_bits width K N tile zp A Ps inv lo hi :=
 VektoRvv.RvvModel.rv_vle_f32_list width
 (sublist (16*tile) (16*tile+width) (reference_values K N zp A Ps inv lo hi)).

Lemma open_two_nat : forall i Ps (K wb:Z),
 (S i<length Ps)%nat ->
 packed K wb Ps --||--
 (packed K wb (firstn i Ps) **
  block K (wb+Z.of_nat i*panel_bytes K) (nth i Ps empty_panel) **
  block K (wb+Z.of_nat (S i)*panel_bytes K) (nth (S i) Ps empty_panel) **
  packed K (wb+Z.of_nat (S(S i))*panel_bytes K) (skipn (S(S i)) Ps)).
Proof.
 induction i as [|i IH];intros Ps K wb Hi;destruct Ps as [|p ps];try (cbn in Hi;lia).
 - destruct ps as [|q qs];try (cbn in Hi;lia).
   cbn [packed firstn nth skipn Z.of_nat Pos.of_succ_nat].
   replace (Z.pos(Pos.succ 1)) with 2 by reflexivity.
   replace (wb+0*panel_bytes K) with wb by ring.
   replace (wb+1*panel_bytes K) with (wb+panel_bytes K) by ring.
   replace (wb+2*panel_bytes K) with (wb+panel_bytes K+panel_bytes K) by ring.
   split;entailer!.
 - cbn [packed firstn nth skipn]. rewrite IH by (cbn in Hi;lia).
   rewrite !Nat2Z.inj_succ.
   replace (wb+Z.succ (Z.of_nat i)*panel_bytes K) with (wb+panel_bytes K+Z.of_nat i*panel_bytes K) by (unfold Z.succ;ring).
   replace (wb+Z.succ (Z.succ (Z.of_nat i))*panel_bytes K) with (wb+panel_bytes K+Z.succ (Z.of_nat i)*panel_bytes K) by (unfold Z.succ;ring).
   replace (wb+Z.succ (Z.succ (Z.succ (Z.of_nat i)))*panel_bytes K) with (wb+panel_bytes K+Z.succ (Z.succ (Z.of_nat i))*panel_bytes K) by (unfold Z.succ;ring).
   split;entailer!.
Qed.
Lemma open_two : forall (K wb:Z) Ps t,
 0<=t ->t+2<=Zlength Ps ->
 packed K wb Ps --||-- packed_frame2 K wb Ps t **
 block K (wb+t*panel_bytes K) (panel_at Ps t) **
 block K (wb+(t+1)*panel_bytes K) (panel_at Ps (t+1)).
Proof.
 intros K wb Ps t Ht Hlen.
 rewrite (open_two_nat (Z.to_nat t) Ps K wb) by (rewrite Zlength_correct in Hlen;lia).
 unfold packed_frame2,panel_at,Znth.
 replace (Z.to_nat (t+1)) with (S(Z.to_nat t)) by lia.
 rewrite !Nat2Z.inj_succ,Z2Nat.id by lia.
 replace (Z.succ t) with (t+1) by lia.
 replace (Z.succ (t+1)) with (t+2) by lia.
 split;entailer!.
Qed.
Print Assumptions open_two.

Definition tile_width_ok N tile width :=0<=tile<panel_count N /\ width=Z.min 16 (N-16*tile).

(* Exact names for internal disjunctions; no public-domain restriction. *)
Definition tile_progress_ok N nc :=nc=0 \/ (N-nc) mod 16=0.
Definition pointer_state_ok nc current cb tile stride :=nc=0 \/ current=cb+tile*stride.
Lemma tile_progress_ok_definition : forall N nc,
 tile_progress_ok N nc <-> nc=0 \/ (N-nc) mod 16=0.
Proof. reflexivity. Qed.
Lemma pointer_state_ok_definition : forall nc current cb tile stride,
 pointer_state_ok nc current cb tile stride <-> nc=0 \/ current=cb+tile*stride.
Proof. reflexivity. Qed.
Print Assumptions tile_progress_ok_definition.
Print Assumptions pointer_state_ok_definition.

Definition cell_stride stride :=stride/4.
