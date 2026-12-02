From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From QC4W Require Import NibbleModel.
Require Import VektoRvv.RvvModel ClampExamples StridedOutput.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Module R := VektoRvv.RvvModel.
Record panel := { sums:list Z; weights:list Z; scales:list fp32; biases:list fp32 }.
Definition empty_panel := {|sums:=[];weights:=[];scales:=[];biases:=[]|}.
Definition panel_at Ps t := Znth t Ps empty_panel.
Definition panel_wf K p := Zlength(sums p)=16 /\ Zlength(weights p)=8*rounded_depth K /\
 Zlength(scales p)=16 /\ Zlength(biases p)=16.
Definition a_extent K := 8*((rounded_depth K+7)/8).
Definition block (K wb:Z) p :=
 IntArray.full wb 16 (sums p) **
 CharArray.full (wb+64) (8*rounded_depth K) (weights p) **
 FloatArray.full (wb+64+8*rounded_depth K) 16 (scales p) **
 FloatArray.full (wb+128+8*rounded_depth K) 16 (biases p).
Fixpoint packed (K wb:Z) Ps := match Ps with
 |[]=>emp |p::ps=>block K wb p ** packed K (wb+panel_bytes K) ps end.
Lemma packed_app : forall X Y (K wb:Z),
 packed K wb (X++Y) --||--
 packed K wb X ** packed K (wb+Zlength X*panel_bytes K) Y.
Proof.
 induction X as [|p X IH];intros Y K wb;cbn [packed app].
 - rewrite Zlength_nil;replace (wb+0*panel_bytes K) with wb by ring;split;entailer!.
 - rewrite IH. rewrite Zlength_cons.
   replace (wb+Z.succ (Zlength X)*panel_bytes K) with (wb+panel_bytes K+Zlength X*panel_bytes K) by (unfold Z.succ;ring).
   split;entailer!.
Qed.
Definition packed_frame K wb Ps t :=
 packed K wb (firstn (Z.to_nat t) Ps) **
 packed K (wb+(t+1)*panel_bytes K) (skipn (S (Z.to_nat t)) Ps).
Lemma open_panel_nat : forall i Ps (K wb:Z),
 (i<length Ps)%nat ->
 packed K wb Ps --||--
 (packed K wb (firstn i Ps) **
  block K (wb+Z.of_nat i*panel_bytes K) (nth i Ps empty_panel) **
  packed K (wb+Z.of_nat (S i)*panel_bytes K) (skipn (S i) Ps)).
Proof.
 induction i as [|i IH];intros Ps K wb Hi;destruct Ps as [|p ps];try (cbn in Hi;lia).
 - cbn [packed firstn nth skipn Z.of_nat Pos.of_succ_nat].
   replace (wb+0*panel_bytes K) with wb by ring.
   replace (wb+1*panel_bytes K) with (wb+panel_bytes K) by ring.
   split;entailer!.
 - cbn [packed firstn nth skipn]. rewrite IH by (cbn in Hi;lia).
   rewrite !Nat2Z.inj_succ.
   replace (wb+Z.succ (Z.of_nat i)*panel_bytes K) with (wb+panel_bytes K+Z.of_nat i*panel_bytes K) by (unfold Z.succ;ring).
   replace (wb+Z.succ (Z.succ (Z.of_nat i))*panel_bytes K) with (wb+panel_bytes K+Z.succ (Z.of_nat i)*panel_bytes K) by (unfold Z.succ;ring).
   split;entailer!.
Qed.
Lemma open_panel : forall (K wb:Z) Ps t,
 0<=t<Zlength Ps ->
 packed K wb Ps --||-- packed_frame K wb Ps t ** block K (wb+t*panel_bytes K) (panel_at Ps t).
Proof.
 intros K wb Ps t Ht.
 rewrite (open_panel_nat (Z.to_nat t) Ps K wb) by (rewrite Zlength_correct in Ht;lia).
 unfold packed_frame,panel_at,Znth.
 rewrite Z2Nat.id by lia. rewrite Nat2Z.inj_succ,Z2Nat.id by lia.
 replace (Z.succ t) with (t+1) by lia;split;entailer!.
Qed.
Definition byte_weight p depth lane :=
 let b:=R.u8 (Znth (16*(depth/2)+lane) (weights p) 0) in
 if depth mod 2=?0 then R.rv_sll8 b 4 else R.rv_and8 b (-16).
Fixpoint acc_nat (d:nat) p zp lane A := match d with
 |O=>R.rv_mul32 (R.u32(Znth lane (sums p) 0)) zp
 |S d'=>R.rv_wadd32_16 (acc_nat d' p zp lane A)
             (R.rv_wmul8_16 (byte_weight p (Z.of_nat d') lane) (R.u8(Znth (Z.of_nat d') A 0)))
 end.
Definition acc_prefix d p zp lane A :=acc_nat (Z.to_nat d) p zp lane A.
Definition lane_value K p zp lane A inv lo hi :=
 R.of32 (fixed_clamp
 (R.rv_ffma (R.rv_fmul (R.rv_fcvt_f_x (R.rv_sra32 (acc_prefix (rounded_depth K) p zp lane A) 4)) (R.bits32 inv))
 (R.bits32(Znth lane (scales p) (R.of32 0))) (R.bits32(Znth lane (biases p) (R.of32 0))))
 (R.bits32 lo) (R.bits32 hi)).
Definition reference_values K N zp A Ps inv lo hi :=
 R.vgen N (fun col=>lane_value K (panel_at Ps (col/16)) zp (col mod 16) A inv lo hi).
Fixpoint output_prefix (tiles:nat) N stride V state := match tiles with
 |O=>state
 |S t=>let r:=Z.min 16 (N-16*Z.of_nat t) in
       overlay (output_extent N stride) (Z.of_nat t*(stride/4)) r
       (output_prefix t N stride V state) (sublist (16*Z.of_nat t) (16*Z.of_nat t+r) V)
 end.
Definition reference_output N stride V O :=output_prefix (Z.to_nat(panel_count N)) N stride V O.
Definition domain mr N K Ps stride :=
 mr=1 /\ 0<N /\ 0<K /\ Zlength Ps=panel_count N /\ Forall (panel_wf K) Ps /\ output_layout N stride.
Definition capacity N K stride a w c :=
 0<a /\ 0<w /\ 0<c /\ w mod 4=0 /\
 a+a_extent K<=18446744073709551615 /\
 w+panel_count N*panel_bytes K<=18446744073709551615 /\
 c+4*output_extent N stride<=18446744073709551615.
Print Assumptions open_panel.
