(* Lane-level model of the Hexagon HVX (128-byte mode) instructions used by
   xnn_x8_lut_ukernel__hvx_vlut32_u128.  Vectors are `list Z` (bytes 0..255,
   128 lanes); a vector pair is (lo, hi).  Every instruction is a named function.
   Sources: see HvxModel.sources.md.  Fidelity evidence: contracts/difftest/hvx_results.txt. *)
Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
Import ListNotations.
Open Scope Z_scope.


Definition vwidth : Z := 128.
Definition hseq (n : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat n)).
Definition vgen (f : Z -> Z) : list Z := map f (hseq vwidth).

Definition is_byte (x : Z) : Prop := 0 <= x < 256.
Definition is_vec (v : list Z) : Prop := Zlength v = vwidth /\ Forall is_byte v.

(* HVX_UVector load / store of one 128-byte vector at byte address a of memory mem.
   Lanes outside mem read as 0 (the real value is unconstrained; see the tail lemma). *)
Definition hvx_vloadu (mem : list Z) (a : Z) : list Z := vgen (fun i => Znth (a + i) mem 0).
Definition hvx_vstore (mem : list Z) (a : Z) (v : list Z) : list Z :=
  firstn (Z.to_nat a) mem ++ v ++ skipn (Z.to_nat (a + vwidth)) mem.

(* Vd=vror(Vu,Rt):  Vd.ub[k] = Vu.ub[(k+Rt)&(VWIDTH-1)] *)
Definition hvx_vror (vu : list Z) (rt : Z) : list Z :=
  vgen (fun k => Znth (Z.land (k + rt) (vwidth - 1)) vu 0).

(* Vdd=vshuff(Vu,Vv,Rt):  Vdd.v[0]=Vv; Vdd.v[1]=Vu;
   for offset=1; offset<VWIDTH; offset<<=1: if (Rt&offset) for k with !(k&offset): SWAP(Vdd.v[1].ub[k], Vdd.v[0].ub[k+offset]).
   The pair is (v[0], v[1]).  One stage, as lane functions: *)
Definition hvx_vshuff_stage (off : Z) (p : list Z * list Z) : list Z * list Z :=
  let a := fst p in let b := snd p in
  (vgen (fun k => if Z.land k off =? 0 then Znth k a 0 else Znth (k - off) b 0),
   vgen (fun k => if Z.land k off =? 0 then Znth (k + off) a 0 else Znth k b 0)).

Definition vshuff_offsets : list Z := [1; 2; 4; 8; 16; 32; 64].

Definition hvx_vshuff (vu vv : list Z) (rt : Z) : list Z * list Z :=
  fold_left (fun p off => if Z.land rt off =? 0 then p else hvx_vshuff_stage off p)
            vshuff_offsets (vv, vu).

Definition hvx_lo_W (w : list Z * list Z) : list Z := fst w.
Definition hvx_hi_W (w : list Z * list Z) : list Z := snd w.

(* vlut32, 128-byte mode:
     matchval = Rt & 7; oddhalf = (Rt >> 1) & 1; idx = Vu.ub[i];
     Vd.b[i] = ((idx & 0xE0) == (matchval << 5)) ? Vv.h[idx % 64].b[oddhalf] : 0
   with Vv.h[h].b[o] = Vv.ub[2h+o]. *)
Definition hvx_lut32_lane (idx : Z) (vv : list Z) (rt : Z) : Z :=
  if Z.land idx 224 =? Z.shiftl (Z.land rt 7) 5
  then Znth (2 * (idx mod 64) + Z.land (Z.shiftr rt 1) 1) vv 0
  else 0.

(* Q6_Vb_vlut32_VbVbR(Vu,Vv,Rt) *)
Definition hvx_vlut32 (vu vv : list Z) (rt : Z) : list Z :=
  map (fun x => hvx_lut32_lane x vv rt) vu.

(* Q6_Vb_vlut32or_VbVbVbR(Vx,Vu,Vv,Rt):  Vx.b[i] |= (lane as above) *)
Definition hvx_vlut32or (vx vu vv : list Z) (rt : Z) : list Z :=
  map (fun p => Z.lor (fst p) (hvx_lut32_lane (snd p) vv rt)) (combine vx vu).


(* ---- list-valued forms used by the contracts of contracts/hvx.h ---- *)
(* a vector pair as 256 lanes, low vector first *)
Definition hvx_vshuffW (vu vv : list Z) (rt : Z) : list Z :=
  hvx_lo_W (hvx_vshuff vu vv rt) ++ hvx_hi_W (hvx_vshuff vu vv rt).
Definition hvx_loW (w : list Z) : list Z := sublist 0 128 w.

(* the target's table re-layout and lookup chain, in the target's operation order *)
Definition hvx_lut_vtable (vt : list Z) : list Z :=
  hvx_loW (hvx_vshuffW (hvx_vror vt 64) vt (-1)).

Definition hvx_lut_vy (vtable0 vtable1 vx : list Z) : list Z :=
  let vy := hvx_vlut32 vx vtable0 0 in
  let vy := hvx_vlut32or vy vx vtable0 1 in
  let vy := hvx_vlut32or vy vx vtable0 2 in
  let vy := hvx_vlut32or vy vx vtable0 3 in
  let vy := hvx_vlut32or vy vx vtable1 4 in
  let vy := hvx_vlut32or vy vx vtable1 5 in
  let vy := hvx_vlut32or vy vx vtable1 6 in
  let vy := hvx_vlut32or vy vx vtable1 7 in
  vy.

(* ---- helper lemmas on Znth / hseq ---- *)
Lemma Zlength_map : forall (A B : Type) (f : A -> B) l, Zlength (map f l) = Zlength l.
Proof. intros. rewrite !Zlength_correct. rewrite length_map. reflexivity. Qed.

Lemma Zlength_hseq : forall n, 0 <= n -> Zlength (hseq n) = n.
Proof.
  intros. unfold hseq. rewrite Zlength_correct. rewrite length_map, length_seq. lia.
Qed.

Lemma Znth_map_hseq : forall n i (f : Z -> Z) d, 0 <= i < n ->
  Znth i (map f (hseq n)) d = f i.
Proof.
  intros n i f d H. unfold Znth, hseq.
  rewrite map_map.
  rewrite (nth_indep _ d (f (Z.of_nat 0))).
  - rewrite (map_nth (fun x => f (Z.of_nat x)) (seq 0 (Z.to_nat n)) 0%nat (Z.to_nat i)).
    rewrite seq_nth by lia.
    f_equal. lia.
  - rewrite length_map, length_seq. lia.
Qed.

Lemma Zlength_vgen : forall f, Zlength (vgen f) = vwidth.
Proof. intros. unfold vgen. rewrite Zlength_map. apply Zlength_hseq. unfold vwidth. lia. Qed.

Lemma Znth_vgen : forall f i d, 0 <= i < vwidth -> Znth i (vgen f) d = f i.
Proof. intros. unfold vgen. apply Znth_map_hseq. assumption. Qed.

Lemma Znth_app1 : forall (l1 l2 : list Z) i d, 0 <= i < Zlength l1 -> Znth i (l1 ++ l2) d = Znth i l1 d.
Proof.
  intros. rewrite Zlength_correct in *. unfold Znth. apply app_nth1. lia.
Qed.

Lemma Znth_app2 : forall (l1 l2 : list Z) i d, Zlength l1 <= i -> Znth i (l1 ++ l2) d = Znth (i - Zlength l1) l2 d.
Proof.
  intros. rewrite Zlength_correct in *. unfold Znth. rewrite app_nth2 by lia.
  f_equal. lia.
Qed.

(* ---- well-definedness: output lengths (and byte-ness where it holds) ---- *)
Lemma hvx_vloadu_length : forall mem a, Zlength (hvx_vloadu mem a) = 128.
Proof. intros. apply Zlength_vgen. Qed.

Lemma hvx_vror_length : forall v rt, Zlength (hvx_vror v rt) = 128.
Proof. intros. apply Zlength_vgen. Qed.

Lemma hvx_vshuff_stage_length : forall off p,
  Zlength (fst (hvx_vshuff_stage off p)) = 128 /\ Zlength (snd (hvx_vshuff_stage off p)) = 128.
Proof. intros. split; apply Zlength_vgen. Qed.

Lemma hvx_vshuff_length : forall vu vv rt,
  Zlength vu = 128 -> Zlength vv = 128 ->
  Zlength (hvx_lo_W (hvx_vshuff vu vv rt)) = 128 /\ Zlength (hvx_hi_W (hvx_vshuff vu vv rt)) = 128.
Proof.
  intros vu vv rt Hu Hv. unfold hvx_vshuff, hvx_lo_W, hvx_hi_W, vshuff_offsets.
  assert (forall (offs : list Z) (p : list Z * list Z),
    Zlength (fst p) = 128 -> Zlength (snd p) = 128 ->
    let q := fold_left (fun p off => if Z.land rt off =? 0 then p else hvx_vshuff_stage off p) offs p in
    Zlength (fst q) = 128 /\ Zlength (snd q) = 128) as H.
  { induction offs as [|o offs IH]; intros p H1 H2; simpl.
    - split; assumption.
    - apply IH.
      + destruct (Z.land rt o =? 0); [assumption | apply Zlength_vgen].
      + destruct (Z.land rt o =? 0); [assumption | apply Zlength_vgen]. }
  apply (H _ (vv, vu)); assumption.
Qed.

Lemma hvx_vlut32_length : forall vu vv rt, Zlength (hvx_vlut32 vu vv rt) = Zlength vu.
Proof. intros. apply Zlength_map. Qed.

Lemma hvx_vlut32or_length : forall vx vu vv rt,
  Zlength vx = Zlength vu -> Zlength (hvx_vlut32or vx vu vv rt) = Zlength vx.
Proof.
  intros. unfold hvx_vlut32or. rewrite Zlength_map. rewrite !Zlength_correct in *.
  rewrite length_combine. lia.
Qed.

Lemma hvx_vstore_length : forall mem a v,
  0 <= a -> a + vwidth <= Zlength mem -> Zlength v = vwidth ->
  Zlength (hvx_vstore mem a v) = Zlength mem.
Proof.
  intros. unfold hvx_vstore. rewrite !Zlength_app.
  rewrite !Zlength_correct in *. rewrite length_firstn, length_skipn. lia.
Qed.

(* lane characterisations used by the proofs *)
Lemma hvx_vror_lane : forall v rt k, 0 <= k < 128 ->
  Znth k (hvx_vror v rt) 0 = Znth (Z.land (k + rt) 127) v 0.
Proof. intros. unfold hvx_vror. rewrite Znth_vgen by (unfold vwidth in *; lia). reflexivity. Qed.

Lemma hvx_vloadu_lane : forall mem a k, 0 <= k < 128 ->
  Znth k (hvx_vloadu mem a) 0 = Znth (a + k) mem 0.
Proof. intros. unfold hvx_vloadu. rewrite Znth_vgen by (unfold vwidth in *; lia). reflexivity. Qed.
