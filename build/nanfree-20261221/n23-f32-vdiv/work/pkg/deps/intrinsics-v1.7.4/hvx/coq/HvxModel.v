(* HvxLib.HvxModel -- unified model of the Hexagon HVX (128-byte mode, __HVX_ARCH__ >= 66) instructions used by the
   approved packages W06 (x8-lut hvx vlut32) and W15 (f32-vcopysign hvx).

   Representation (supervisor ruling 1/5): a register is a list of unsigned lane values; HVX_Vector = 128 bytes
   (Z in [0,256)), HVX_VectorPair = 256 bytes, low vector first.  32-bit-lane operations are defined on the byte lists
   (little-endian); the 32-bit word view `hvx_words` and the inverse `bytes_of_words` are view functions with
   round-trip lemmas.  Every instruction is a deterministic function; nothing here is assumed: only definitions and
   lemmas.  Faithfulness of the functions to the real instructions is differential-test evidence
   (lib/hvx/difftest, qemu-hexagon), not a proof. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- generator and extensionality ---- *)
Definition hgen {A : Type} (n : Z) (f : Z -> A) : list A := map f (Zseq 0 (Z.to_nat n)).

Lemma Zlength_hgen : forall {A : Type} n (f : Z -> A), 0 <= n -> Zlength (hgen n f) = n.
Proof.
  intros A n f H. unfold hgen. rewrite Zlength_correct, length_map, Zseq_length. lia.
Qed.

Lemma Znth_hgen : forall {A : Type} n (f : Z -> A) j d, 0 <= j < n -> Znth j (hgen n f) d = f j.
Proof.
  intros A n f j d H. unfold hgen, Znth.
  assert (Hl : (Z.to_nat j < length (map f (Zseq 0 (Z.to_nat n))))%nat)
    by (rewrite length_map, Zseq_length; lia).
  rewrite (nth_indep _ d (f 0) Hl).
  rewrite (map_nth f (Zseq 0 (Z.to_nat n)) 0 (Z.to_nat j)).
  rewrite Zseq_nth by lia. f_equal. lia.
Qed.

Lemma list_ext_Znth : forall (l1 l2 : list Z), Zlength l1 = Zlength l2 ->
  (forall i, 0 <= i < Zlength l1 -> Znth i l1 0 = Znth i l2 0) -> l1 = l2.
Proof.
  intros l1 l2 HL H. apply (nth_ext l1 l2 0 0).
  - rewrite !Zlength_correct in HL. lia.
  - intros n Hn. specialize (H (Z.of_nat n)). unfold Znth in H. rewrite Nat2Z.id in H.
    apply H. rewrite Zlength_correct. lia.
Qed.

Lemma hgen_ext : forall n (f g : Z -> Z), 0 <= n -> (forall i, 0 <= i < n -> f i = g i) -> hgen n f = hgen n g.
Proof.
  intros n f g Hn H. apply list_ext_Znth.
  - rewrite !Zlength_hgen by lia. reflexivity.
  - intros i Hi. rewrite Zlength_hgen in Hi by lia. rewrite !Znth_hgen by lia. apply H; lia.
Qed.

Definition is_byte (x : Z) : Prop := 0 <= x < 256.
Definition is_bvec (n : Z) (v : list Z) : Prop := Zlength v = n /\ Forall is_byte v.

Lemma is_bvec_Znth : forall n v i, is_bvec n v -> 0 <= i < n -> 0 <= Znth i v 0 < 256.
Proof.
  intros n v i [HL HF] Hi. rewrite Forall_forall in HF. unfold Znth.
  apply HF. apply nth_In. rewrite Zlength_correct in HL. lia.
Qed.

Lemma is_bvec_hgen : forall n f, 0 <= n -> (forall i, 0 <= i < n -> 0 <= f i < 256) -> is_bvec n (hgen n f).
Proof.
  intros n f Hn H. split. apply Zlength_hgen; lia.
  unfold hgen. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [i [<- Hi]].
  assert (Hi' : 0 <= i < n).
  { assert (Hn' : In i (Zseq 0 (Z.to_nat n))) by exact Hi.
    destruct (In_nth _ _ 0 Hn') as [k [Hk Hnk]]. rewrite Zseq_length in Hk.
    rewrite Zseq_nth in Hnk by exact Hk. lia. }
  unfold is_byte. apply H; lia.
Qed.

(* ---- 32-bit little-endian helpers ---- *)
Definition M32 : Z := 4294967296.
(* byte k (0 = least significant) of the 32-bit pattern of w *)
Definition u32_byte (w k : Z) : Z := Z.land (Z.shiftr w (8 * k)) 255.
Definition word_of_bytes (b0 b1 b2 b3 : Z) : Z := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.

(* n 32-bit words as 4n little-endian bytes *)
Definition bytes_of_words (n : Z) (X : list Z) : list Z :=
  hgen (4 * n) (fun i => u32_byte (Znth (i / 4) X 0) (i mod 4)).
(* the j-th 32-bit word of a byte list *)
Definition hvx_word (V : list Z) (j : Z) : Z :=
  word_of_bytes (Znth (4 * j) V 0) (Znth (4 * j + 1) V 0) (Znth (4 * j + 2) V 0) (Znth (4 * j + 3) V 0).
(* 32-bit word view of a register (32 words) *)
Definition hvx_words (V : list Z) : list Z := hgen 32 (hvx_word V).

Lemma u32_byte_div : forall w k, 0 <= k -> u32_byte w k = (w / 2 ^ (8 * k)) mod 256.
Proof.
  intros w k Hk. unfold u32_byte. rewrite Z.shiftr_div_pow2 by lia.
  replace 255 with (Z.ones 8) by reflexivity. rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma u32_byte_0 : forall w, u32_byte w 0 = w mod 256.
Proof. intros. rewrite u32_byte_div by lia. simpl. rewrite Z.div_1_r. reflexivity. Qed.
Lemma u32_byte_1 : forall w, u32_byte w 1 = (w / 256) mod 256.
Proof. intros. rewrite u32_byte_div by lia. reflexivity. Qed.
Lemma u32_byte_2 : forall w, u32_byte w 2 = (w / 65536) mod 256.
Proof. intros. rewrite u32_byte_div by lia. reflexivity. Qed.
Lemma u32_byte_3 : forall w, u32_byte w 3 = (w / 16777216) mod 256.
Proof. intros. rewrite u32_byte_div by lia. reflexivity. Qed.

Lemma u32_byte_range : forall w k, 0 <= k -> 0 <= u32_byte w k < 256.
Proof. intros. rewrite u32_byte_div by lia. apply Z.mod_pos_bound. lia. Qed.

Lemma div_mod_exact : forall a d q r, 0 < d -> 0 <= r < d -> a = d * q + r -> a / d = q /\ a mod d = r.
Proof.
  intros a d q r Hd Hr Ha. split.
  - symmetry. apply Z.div_unique_pos with (r := r); lia.
  - symmetry. apply Z.mod_unique_pos with (q := q); lia.
Qed.

Lemma u32_byte_word : forall b0 b1 b2 b3 r, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  0 <= r < 4 -> u32_byte (word_of_bytes b0 b1 b2 b3) r = match r with 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 end.
Proof.
  intros b0 b1 b2 b3 r H0 H1 H2 H3 Hr. unfold word_of_bytes.
  assert (Hr' : r = 0 \/ r = 1 \/ r = 2 \/ r = 3) by lia.
  destruct (div_mod_exact (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 256 (b1 + 256 * b2 + 65536 * b3) b0) as [Q1 R1]; try lia.
  destruct (div_mod_exact (b1 + 256 * b2 + 65536 * b3) 256 (b2 + 256 * b3) b1) as [Q2 R2]; try lia.
  destruct (div_mod_exact (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 65536 (b2 + 256 * b3) (b0 + 256 * b1)) as [Q3 R3]; try lia.
  destruct (div_mod_exact (b2 + 256 * b3) 256 b3 b2) as [Q4 R4]; try lia.
  destruct (div_mod_exact (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 16777216 b3 (b0 + 256 * b1 + 65536 * b2)) as [Q5 R5]; try lia.
  destruct (div_mod_exact b3 256 0 b3) as [Q6 R6]; try lia.
  destruct Hr' as [-> | [-> | [-> | ->]]]; cbv iota.
  - rewrite u32_byte_0. exact R1.
  - rewrite u32_byte_1. rewrite Q1. exact R2.
  - rewrite u32_byte_2. rewrite Q3. exact R4.
  - rewrite u32_byte_3. rewrite Q5. exact R6.
Qed.

Lemma word_of_u32_bytes : forall x, 0 <= x < M32 ->
  word_of_bytes (u32_byte x 0) (u32_byte x 1) (u32_byte x 2) (u32_byte x 3) = x.
Proof.
  intros x Hx. unfold M32 in Hx. unfold word_of_bytes.
  rewrite u32_byte_0, u32_byte_1, u32_byte_2, u32_byte_3.
  assert (E2 : x / 65536 = x / 256 / 256) by (rewrite Z.div_div by lia; reflexivity).
  assert (E3 : x / 16777216 = x / 256 / 256 / 256) by (rewrite !Z.div_div by lia; reflexivity).
  rewrite E2, E3.
  pose proof (Z.div_mod x 256 ltac:(lia)) as D1.
  pose proof (Z.div_mod (x / 256) 256 ltac:(lia)) as D2.
  pose proof (Z.div_mod (x / 256 / 256) 256 ltac:(lia)) as D3.
  assert (H1 : x / 256 < 16777216) by (apply Z.div_lt_upper_bound; lia).
  assert (H2 : x / 256 / 256 < 65536) by (apply Z.div_lt_upper_bound; lia).
  assert (H3 : x / 256 / 256 / 256 < 256) by (apply Z.div_lt_upper_bound; lia).
  assert (H4 : 0 <= x / 256 / 256 / 256) by (repeat (apply Z.div_pos; [|lia]); lia).
  rewrite (Z.mod_small (x / 256 / 256 / 256) 256) by lia.
  lia.
Qed.

Lemma u32_byte_land : forall x y k, u32_byte (Z.land x y) k = Z.land (u32_byte x k) (u32_byte y k).
Proof.
  intros. unfold u32_byte. rewrite Z.shiftr_land.
  apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.testbit (Z.shiftr x (8 * k)) n), (Z.testbit (Z.shiftr y (8 * k)) n), (Z.testbit 255 n); reflexivity.
Qed.

Lemma u32_byte_lor : forall x y k, u32_byte (Z.lor x y) k = Z.lor (u32_byte x k) (u32_byte y k).
Proof.
  intros. unfold u32_byte. rewrite Z.shiftr_lor.
  apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.lor_spec, !Z.land_spec.
  destruct (Z.testbit (Z.shiftr x (8 * k)) n), (Z.testbit (Z.shiftr y (8 * k)) n), (Z.testbit 255 n); reflexivity.
Qed.

(* ---- views: round trips ---- *)
Lemma hvx_word_range : forall V j, is_bvec 128 V -> 0 <= j < 32 -> 0 <= hvx_word V j < M32.
Proof.
  intros V j HV Hj. unfold hvx_word, word_of_bytes, M32.
  pose proof (is_bvec_Znth _ _ (4 * j) HV) as A0.
  pose proof (is_bvec_Znth _ _ (4 * j + 1) HV) as A1.
  pose proof (is_bvec_Znth _ _ (4 * j + 2) HV) as A2.
  pose proof (is_bvec_Znth _ _ (4 * j + 3) HV) as A3.
  assert (0 <= Znth (4 * j) V 0 < 256) by (apply A0; lia).
  assert (0 <= Znth (4 * j + 1) V 0 < 256) by (apply A1; lia).
  assert (0 <= Znth (4 * j + 2) V 0 < 256) by (apply A2; lia).
  assert (0 <= Znth (4 * j + 3) V 0 < 256) by (apply A3; lia).
  lia.
Qed.

Lemma byte_of_word : forall V j r, is_bvec 128 V -> 0 <= j < 32 -> 0 <= r < 4 ->
  u32_byte (hvx_word V j) r = Znth (4 * j + r) V 0.
Proof.
  intros V j r HV Hj Hr. unfold hvx_word.
  assert (0 <= Znth (4 * j) V 0 < 256) by (apply (is_bvec_Znth 128); auto; lia).
  assert (0 <= Znth (4 * j + 1) V 0 < 256) by (apply (is_bvec_Znth 128); auto; lia).
  assert (0 <= Znth (4 * j + 2) V 0 < 256) by (apply (is_bvec_Znth 128); auto; lia).
  assert (0 <= Znth (4 * j + 3) V 0 < 256) by (apply (is_bvec_Znth 128); auto; lia).
  rewrite u32_byte_word by assumption.
  assert (Hr' : r = 0 \/ r = 1 \/ r = 2 \/ r = 3) by lia.
  destruct Hr' as [-> | [-> | [-> | ->]]]; first [reflexivity | (f_equal; lia)].
Qed.

Lemma Zlength_bytes_of_words : forall n X, 0 <= n -> Zlength (bytes_of_words n X) = 4 * n.
Proof. intros. unfold bytes_of_words. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_words : forall V, Zlength (hvx_words V) = 32.
Proof. intros. unfold hvx_words. apply Zlength_hgen. lia. Qed.

Lemma div4_bounds : forall i n, 0 <= i < 4 * n -> 0 <= i / 4 < n.
Proof. intros. split. apply Z.div_pos; lia. apply Z.div_lt_upper_bound; lia. Qed.

Lemma Znth_bytes_of_words : forall n X j r, 0 <= j < n -> 0 <= r < 4 ->
  Znth (4 * j + r) (bytes_of_words n X) 0 = u32_byte (Znth j X 0) r.
Proof.
  intros n X j r Hj Hr. unfold bytes_of_words. rewrite Znth_hgen; [|split; lia].
  destruct (div_mod_exact (4 * j + r) 4 j r) as [Q R]; try lia. rewrite Q, R. reflexivity.
Qed.

Lemma Znth_hvx_words : forall V j, 0 <= j < 32 -> Znth j (hvx_words V) 0 = hvx_word V j.
Proof. intros. unfold hvx_words. apply Znth_hgen. lia. Qed.

(* bytes -> words -> bytes *)
Lemma bytes_words_bytes : forall V, is_bvec 128 V -> bytes_of_words 32 (hvx_words V) = V.
Proof.
  intros V HV. apply list_ext_Znth.
  - rewrite Zlength_bytes_of_words by lia. destruct HV as [HL _]. rewrite HL. reflexivity.
  - intros i Hi. rewrite Zlength_bytes_of_words in Hi by lia.
    pose proof (div4_bounds i 32 Hi) as D. pose proof (Z.mod_pos_bound i 4 ltac:(lia)) as M.
    replace i with (4 * (i / 4) + i mod 4) at 1 by (symmetry; apply Z.div_mod; lia).
    rewrite Znth_bytes_of_words by lia. rewrite Znth_hvx_words by lia.
    rewrite byte_of_word by (auto; lia). f_equal. pose proof (Z.div_mod i 4 ltac:(lia)). lia.
Qed.

Definition words_in_range (X : list Z) : Prop := Zlength X = 32 /\ forall j, 0 <= j < 32 -> 0 <= Znth j X 0 < M32.

(* words -> bytes -> words *)
Lemma words_bytes_words : forall X, words_in_range X -> hvx_words (bytes_of_words 32 X) = X.
Proof.
  intros X [HL HR]. apply list_ext_Znth.
  - rewrite Zlength_hvx_words, HL. reflexivity.
  - intros j Hj. rewrite Zlength_hvx_words in Hj. rewrite Znth_hvx_words by lia.
    unfold hvx_word.
    rewrite <- (Z.add_0_r (4 * j)) at 1.
    rewrite (Znth_bytes_of_words 32 X j 0), (Znth_bytes_of_words 32 X j 1),
            (Znth_bytes_of_words 32 X j 2), (Znth_bytes_of_words 32 X j 3) by lia.
    apply word_of_u32_bytes. apply HR. lia.
Qed.

Lemma is_bvec_bytes_of_words : forall n X, 0 <= n -> is_bvec (4 * n) (bytes_of_words n X).
Proof.
  intros. unfold bytes_of_words. apply is_bvec_hgen. lia. intros i Hi. apply u32_byte_range. pose proof (Z.mod_pos_bound i 4 ltac:(lia)). lia.
Qed.

Lemma bytes_of_words_inj : forall X Y, words_in_range X -> words_in_range Y ->
  bytes_of_words 32 X = bytes_of_words 32 Y -> X = Y.
Proof.
  intros X Y HX HY H. rewrite <- (words_bytes_words X HX), <- (words_bytes_words Y HY). rewrite H. reflexivity.
Qed.

(* ---------------------------------------------------------------------------------------------------------------- *)
(* Instructions.  Operand/result lists are byte lists of the register width (128, pair 256).                          *)
(* ---------------------------------------------------------------------------------------------------------------- *)

(* Q6_V_vsplat_R(Rt): every 32-bit lane is the 32-bit pattern of Rt (Rt is an int: any Z is taken mod 2^32) *)
Definition hvx_vsplat (x : Z) : list Z := hgen 128 (fun i => u32_byte x (i mod 4)).

(* Q6_V_vand_VV / Q6_V_vor_VV: bitwise on the 1024 bits (= per byte) *)
Definition hvx_vand (u v : list Z) : list Z := hgen 128 (fun i => Z.land (Znth i u 0) (Znth i v 0)).
Definition hvx_vor (u v : list Z) : list Z := hgen 128 (fun i => Z.lor (Znth i u 0) (Znth i v 0)).

(* Q6_V_vror_VR(Vu, Rt): Vd.ub[k] = Vu.ub[(k + Rt) & 127] *)
Definition hvx_vror (vu : list Z) (rt : Z) : list Z :=
  hgen 128 (fun k => Znth (Z.land (k + rt) 127) vu 0).

(* Q6_W_vshuff_VVR(Vu, Vv, Rt): Vdd.v[0] = Vv; Vdd.v[1] = Vu;
   for (offset = 1; offset < 128; offset <<= 1) if (Rt & offset) for k with !(k & offset): SWAP(Vdd.v[1].ub[k], Vdd.v[0].ub[k + offset]).
   One stage on the pair (v[0], v[1]): *)
Definition hvx_vshuff_stage (off : Z) (p : list Z * list Z) : list Z * list Z :=
  let a := fst p in let b := snd p in
  (hgen 128 (fun k => if Z.land k off =? 0 then Znth k a 0 else Znth (k - off) b 0),
   hgen 128 (fun k => if Z.land k off =? 0 then Znth (k + off) a 0 else Znth k b 0)).
Definition hvx_vshuff_offsets : list Z := [1; 2; 4; 8; 16; 32; 64].
Definition hvx_vshuff (vu vv : list Z) (rt : Z) : list Z * list Z :=
  fold_left (fun p off => if Z.land rt off =? 0 then p else hvx_vshuff_stage off p) hvx_vshuff_offsets (vv, vu).
(* the vector pair as 256 bytes, v[0] (low) first *)
Definition hvx_vshuffW (vu vv : list Z) (rt : Z) : list Z :=
  fst (hvx_vshuff vu vv rt) ++ snd (hvx_vshuff vu vv rt).

(* Q6_V_lo_W / Q6_V_hi_W *)
Definition hvx_loW (w : list Z) : list Z := sublist 0 128 w.
Definition hvx_hiW (w : list Z) : list Z := sublist 128 256 w.

(* vlut32 (128-byte mode): matchval = Rt & 7; oddhalf = (Rt >> 1) & 1; idx = Vu.ub[i];
   Vd.b[i] = ((idx & 0xE0) == (matchval << 5)) ? Vv.h[idx % 64].b[oddhalf] : 0,   Vv.h[h].b[o] = Vv.ub[2h + o]. *)
Definition hvx_lut32_lane (idx : Z) (vv : list Z) (rt : Z) : Z :=
  if Z.land idx 224 =? Z.shiftl (Z.land rt 7) 5
  then Znth (2 * (idx mod 64) + Z.land (Z.shiftr rt 1) 1) vv 0
  else 0.
Definition hvx_vlut32 (vu vv : list Z) (rt : Z) : list Z :=
  hgen 128 (fun i => hvx_lut32_lane (Znth i vu 0) vv rt).
(* Q6_Vb_vlut32or_VbVbVbR(Vx, Vu, Vv, Rt): Vx.b[i] |= (lane as above) *)
Definition hvx_vlut32or (vx vu vv : list Z) (rt : Z) : list Z :=
  hgen 128 (fun i => Z.lor (Znth i vx 0) (hvx_lut32_lane (Znth i vu 0) vv rt)).

(* register copies (struct assignment) *)
Definition hvx_copy (v : list Z) : list Z := v.

(* ---- memory, byte elements ---- *)
(* HVX_UVector / HVX_Vector load from a uint8_t array L (base + idx): the 128 bytes L[idx .. idx+128) *)
Definition hvx_load_u8 (L : list Z) (idx : Z) : list Z := sublist idx (idx + 128) L.
(* store of a whole vector through HVX_UVector* / HVX_Vector*: the 128 bytes *)
Definition hvx_store_u8 (V : list Z) : list Z := V.
(* Q6_V_vstu_variable(addr, n, V): exactly the first n bytes of V are written (n <= 128) *)
Definition hvx_vstu_bytes (n : Z) (V : list Z) : list Z := sublist 0 n V.
(* an aligned HVX_Vector access at address a touches the 128-byte block starting at a - a mod 128 (hardware masking) *)
Definition hvx_align_down (a : Z) : Z := a - a mod 128.

(* ---- length / byte-ness lemmas ---- *)
Lemma Zlength_hvx_vsplat : forall x, Zlength (hvx_vsplat x) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vand : forall u v, Zlength (hvx_vand u v) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vor : forall u v, Zlength (hvx_vor u v) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vror : forall u rt, Zlength (hvx_vror u rt) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vlut32 : forall u v rt, Zlength (hvx_vlut32 u v rt) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vlut32or : forall x u v rt, Zlength (hvx_vlut32or x u v rt) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vshuff_stage : forall off p,
  Zlength (fst (hvx_vshuff_stage off p)) = 128 /\ Zlength (snd (hvx_vshuff_stage off p)) = 128.
Proof. intros. split; apply Zlength_hgen; lia. Qed.

Lemma Zlength_hvx_vshuff : forall vu vv rt, Zlength vu = 128 -> Zlength vv = 128 ->
  Zlength (fst (hvx_vshuff vu vv rt)) = 128 /\ Zlength (snd (hvx_vshuff vu vv rt)) = 128.
Proof.
  intros vu vv rt Hu Hv. unfold hvx_vshuff, hvx_vshuff_offsets.
  assert (forall (offs : list Z) (p : list Z * list Z), Zlength (fst p) = 128 -> Zlength (snd p) = 128 ->
    let q := fold_left (fun p off => if Z.land rt off =? 0 then p else hvx_vshuff_stage off p) offs p in
    Zlength (fst q) = 128 /\ Zlength (snd q) = 128) as H.
  { induction offs as [|o offs IH]; intros p H1 H2; simpl.
    - split; assumption.
    - apply IH; destruct (Z.land rt o =? 0); try assumption; apply Zlength_hgen; lia. }
  apply (H _ (vv, vu)); assumption.
Qed.

Lemma Zlength_hvx_vshuffW : forall vu vv rt, Zlength vu = 128 -> Zlength vv = 128 ->
  Zlength (hvx_vshuffW vu vv rt) = 256.
Proof.
  intros. unfold hvx_vshuffW. rewrite Zlength_app.
  destruct (Zlength_hvx_vshuff vu vv rt H H0) as [A B]. lia.
Qed.

Lemma Zlength_hvx_loW : forall w, Zlength w = 256 -> Zlength (hvx_loW w) = 128.
Proof. intros. unfold hvx_loW. rewrite Zlength_sublist0; lia. Qed.
Lemma Zlength_hvx_hiW : forall w, Zlength w = 256 -> Zlength (hvx_hiW w) = 128.
Proof. intros. unfold hvx_hiW. rewrite Zlength_sublist by lia. lia. Qed.

Lemma Zlength_hvx_load_u8 : forall L idx, 0 <= idx -> idx + 128 <= Zlength L -> Zlength (hvx_load_u8 L idx) = 128.
Proof. intros. unfold hvx_load_u8. rewrite Zlength_sublist by lia. lia. Qed.
Lemma Zlength_hvx_vstu_bytes : forall n V, 0 <= n <= 128 -> Zlength V = 128 -> Zlength (hvx_vstu_bytes n V) = n.
Proof. intros. unfold hvx_vstu_bytes. rewrite Zlength_sublist0; lia. Qed.

Lemma is_bvec_vsplat : forall x, is_bvec 128 (hvx_vsplat x).
Proof. intros. apply is_bvec_hgen. lia. intros i Hi. apply u32_byte_range. pose proof (Z.mod_pos_bound i 4 ltac:(lia)). lia. Qed.

Lemma shiftr8_small : forall a, 0 <= a < 256 -> Z.shiftr a 8 = 0.
Proof. intros. rewrite Z.shiftr_div_pow2 by lia. simpl. apply Z.div_small. lia. Qed.

Lemma lt_256_of_shiftr : forall a, 0 <= a -> Z.shiftr a 8 = 0 -> a < 256.
Proof.
  intros a Ha Hs. rewrite Z.shiftr_div_pow2 in Hs by lia. simpl in Hs.
  apply Z.div_small_iff in Hs; lia.
Qed.

Lemma land_lt_256 : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.land a b < 256.
Proof.
  intros a b Ha Hb.
  assert (0 <= Z.land a b) by (apply Z.land_nonneg; lia).
  split. lia. apply lt_256_of_shiftr; [lia|].
  rewrite Z.shiftr_land, !shiftr8_small by lia. reflexivity.
Qed.

Lemma is_bvec_vand : forall u v, is_bvec 128 u -> is_bvec 128 v -> is_bvec 128 (hvx_vand u v).
Proof.
  intros u v Hu Hv. apply is_bvec_hgen. lia. intros i Hi.
  pose proof (is_bvec_Znth _ _ i Hu Hi). pose proof (is_bvec_Znth _ _ i Hv Hi).
  apply land_lt_256; lia.
Qed.

Lemma lor_lt_256 : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lor a b < 256.
Proof.
  intros a b Ha Hb.
  assert (0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  split. lia. apply lt_256_of_shiftr; [lia|].
  rewrite Z.shiftr_lor, !shiftr8_small by lia. reflexivity.
Qed.

Lemma is_bvec_vor : forall u v, is_bvec 128 u -> is_bvec 128 v -> is_bvec 128 (hvx_vor u v).
Proof.
  intros u v Hu Hv. apply is_bvec_hgen. lia. intros i Hi.
  pose proof (is_bvec_Znth _ _ i Hu Hi). pose proof (is_bvec_Znth _ _ i Hv Hi).
  apply lor_lt_256; lia.
Qed.
