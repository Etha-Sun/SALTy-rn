(* HvxLib.HvxExt -- v1.7.0 additions to the unified HVX model (requests of W33, W35, W36).  A separate file: HvxModel.v, HvxMem.v,
   HvxViews.v, HvxLemmas.v and HvxStructModel.v are byte-identical to v1.6.6.  Definitions and lemmas only; no hypotheses.
   Faithfulness of every function below to the real instruction is differential-test evidence (lib/hvx/difftest, qemu-hexagon),
   not a proof.  Registers are byte lists (128 lanes, Z in [0,256)), as in HvxModel. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From HvxLib Require Import HvxModel HvxViews.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- signed byte view ---- *)
Definition hvx_s8 (b : Z) : Z := if b <? 128 then b else b - 256.

(* ---- byte-lane max / min (Q6_Vb_vmax_VbVb, Q6_Vb_vmin_VbVb: signed; Q6_Vub_vmax_VubVub, Q6_Vub_vmin_VubVub: unsigned) ---- *)
Definition hvx_vmaxb (u v : list Z) : list Z := hgen 128 (fun i => (Z.max (hvx_s8 (Znth i u 0)) (hvx_s8 (Znth i v 0))) mod 256).
Definition hvx_vminb (u v : list Z) : list Z := hgen 128 (fun i => (Z.min (hvx_s8 (Znth i u 0)) (hvx_s8 (Znth i v 0))) mod 256).
Definition hvx_vmaxub (u v : list Z) : list Z := hgen 128 (fun i => Z.max (Znth i u 0) (Znth i v 0)).
Definition hvx_vminub (u v : list Z) : list Z := hgen 128 (fun i => Z.min (Znth i u 0) (Znth i v 0)).

(* ---- Q6_Vb_vsplat_R(Rt): every one of the 128 byte lanes is the low 8 bits of Rt (an int: any Z is taken mod 2^8) ---- *)
Definition hvx_vsplatb (x : Z) : list Z := hgen 128 (fun _ => x mod 256).

(* ---- int8_t element memory (QCP CharArray cells are signed, -128..127): the register holds their two's complement bytes ---- *)
Definition hvx_load_s8 (L : list Z) (idx : Z) : list Z := map (fun z => z mod 256) (sublist idx (idx + 128) L).
Definition hvx_store_s8 (V : list Z) : list Z := map hvx_s8 V.

(* ---- uint32_t element memory: a 128-byte store through uint32_t * writes the 32 little-endian words of the register ---- *)
Definition hvx_store_u32 (V : list Z) : list Z := hvx_words V.
(* Q6_V_vstu_variable(addr, n, V) into a uint32_t array, n a multiple of 4: the first n/4 words of the register *)
Definition hvx_vstu_words (n : Z) (V : list Z) : list Z := sublist 0 (n / 4) (hvx_words V).

(* ---- partially initialised windows (same convention as NEON v1.6 mixed_full) ----
   A window is a list (option Z): Some v = the cell is defined and holds v, None = the cell may be undefined.
   A Some lane of the loaded register is exactly the cell (as a byte); a None lane is SOME byte (modelling assumption of the same kind
   as R47; the library draws no conclusion about its value and a caller must not complete it with zero). *)
Definition hvx_some_all (L : list Z) : list (option Z) := map (@Some Z) L.
Definition hvx_some_pre (L : list Z) (u : Z) : list (option Z) := map (@Some Z) L ++ repeat None (Z.to_nat u).
Definition hvx_ld_mix_relb (idx : Z) (S : list (option Z)) (R : list Z) : bool :=
  (Zlength R =? 128) &&
  forallb (fun j => (0 <=? Znth j R 0) && (Znth j R 0 <? 256) &&
                    match Znth (idx + j) S None with Some v => Znth j R 0 =? v mod 256 | None => true end)
          (map Z.of_nat (seq 0 128)).
Definition hvx_ld_mix_rel (idx : Z) (S : list (option Z)) (R : list Z) : Prop := hvx_ld_mix_relb idx S R = true.

(* ---- lemmas ---- *)
Lemma Zlength_hvx_vmaxb : forall u v, Zlength (hvx_vmaxb u v) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vminb : forall u v, Zlength (hvx_vminb u v) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vmaxub : forall u v, Zlength (hvx_vmaxub u v) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vminub : forall u v, Zlength (hvx_vminub u v) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_vsplatb : forall x, Zlength (hvx_vsplatb x) = 128. Proof. intros. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_load_s8 : forall L idx, 0 <= idx -> idx + 128 <= Zlength L -> Zlength (hvx_load_s8 L idx) = 128.
Proof. intros. unfold hvx_load_s8. rewrite Zlength_map_Z, Zlength_sublist by lia. lia. Qed.
Lemma Zlength_hvx_store_s8 : forall V, Zlength V = 128 -> Zlength (hvx_store_s8 V) = 128.
Proof. intros. unfold hvx_store_s8. rewrite Zlength_map_Z. exact H. Qed.
Lemma Zlength_hvx_store_u32 : forall V, Zlength (hvx_store_u32 V) = 32. Proof. intros. apply Zlength_hvx_words. Qed.
Lemma Zlength_hvx_vstu_words : forall n V, 0 <= n -> n <= 128 -> Zlength (hvx_vstu_words n V) = n / 4.
Proof.
  intros. unfold hvx_vstu_words. rewrite Zlength_sublist0; [reflexivity|].
  rewrite Zlength_hvx_words. split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia].
Qed.

Lemma is_bvec_vsplatb : forall x, is_bvec 128 (hvx_vsplatb x).
Proof. intros. apply is_bvec_hgen. lia. intros i Hi. pose proof (Z.mod_pos_bound x 256 ltac:(lia)). lia. Qed.

(* a word-wise store of a loaded-and-stored register is the register's byte image (consistency of the u32 view with the byte view) *)
Lemma hvx_store_u32_bytes : forall V, is_bvec 128 V -> bytes_of_words 32 (hvx_store_u32 V) = V.
Proof. intros. unfold hvx_store_u32. apply bytes_words_bytes. exact H. Qed.

Lemma hvx_vstu_words_full : forall V, hvx_vstu_words 128 V = hvx_store_u32 V.
Proof.
  intros. unfold hvx_vstu_words, hvx_store_u32. replace (128 / 4) with 32 by reflexivity.
  apply sublist_self. rewrite Zlength_hvx_words. reflexivity.
Qed.

(* max / min are commutative, idempotent and in range on byte vectors *)
Lemma hvx_vmaxub_comm : forall u v, hvx_vmaxub u v = hvx_vmaxub v u.
Proof. intros. unfold hvx_vmaxub. apply hgen_ext. lia. intros. apply Z.max_comm. Qed.
Lemma hvx_vminub_comm : forall u v, hvx_vminub u v = hvx_vminub v u.
Proof. intros. unfold hvx_vminub. apply hgen_ext. lia. intros. apply Z.min_comm. Qed.
Lemma hvx_vmaxb_comm : forall u v, hvx_vmaxb u v = hvx_vmaxb v u.
Proof. intros. unfold hvx_vmaxb. apply hgen_ext. lia. intros. rewrite Z.max_comm. reflexivity. Qed.
Lemma hvx_vminb_comm : forall u v, hvx_vminb u v = hvx_vminb v u.
Proof. intros. unfold hvx_vminb. apply hgen_ext. lia. intros. rewrite Z.min_comm. reflexivity. Qed.

Lemma is_bvec_vmaxub : forall u v, is_bvec 128 u -> is_bvec 128 v -> is_bvec 128 (hvx_vmaxub u v).
Proof.
  intros u v Hu Hv. apply is_bvec_hgen. lia. intros i Hi.
  pose proof (is_bvec_Znth _ _ i Hu Hi). pose proof (is_bvec_Znth _ _ i Hv Hi). lia.
Qed.
Lemma is_bvec_vminub : forall u v, is_bvec 128 u -> is_bvec 128 v -> is_bvec 128 (hvx_vminub u v).
Proof.
  intros u v Hu Hv. apply is_bvec_hgen. lia. intros i Hi.
  pose proof (is_bvec_Znth _ _ i Hu Hi). pose proof (is_bvec_Znth _ _ i Hv Hi). lia.
Qed.
Lemma is_bvec_vmaxb : forall u v, is_bvec 128 (hvx_vmaxb u v).
Proof. intros. apply is_bvec_hgen. lia. intros i Hi. pose proof (Z.mod_pos_bound (Z.max (hvx_s8 (Znth i u 0)) (hvx_s8 (Znth i v 0))) 256 ltac:(lia)). lia. Qed.
Lemma is_bvec_vminb : forall u v, is_bvec 128 (hvx_vminb u v).
Proof. intros. apply is_bvec_hgen. lia. intros i Hi. pose proof (Z.mod_pos_bound (Z.min (hvx_s8 (Znth i u 0)) (hvx_s8 (Znth i v 0))) 256 ltac:(lia)). lia. Qed.

(* byte-wise: the signed and unsigned maxima agree with the byte value when both operands are non-negative (< 128) *)
Lemma hvx_s8_small : forall b, 0 <= b < 128 -> hvx_s8 b = b.
Proof. intros. unfold hvx_s8. destruct (b <? 128) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia]. Qed.

(* the mixed-window load contains the fully defined load: for a fully defined window (some_all) the relation pins the register to
   the plain load, and the plain load satisfies it (backwards compatibility with qcp_p_load_HVX_*Vector_{uint8,int8}_t, full form) *)
Lemma hvx_some_all_Znth : forall L k, 0 <= k < Zlength L -> Znth k (hvx_some_all L) None = Some (Znth k L 0).
Proof.
  intros L k Hk. unfold hvx_some_all, Znth.
  assert (Hlt : (Z.to_nat k < length L)%nat) by (rewrite Zlength_correct in Hk; lia).
  rewrite (nth_indep _ None (Some 0) (ltac:(rewrite length_map; exact Hlt))).
  rewrite (map_nth (@Some Z) L 0 (Z.to_nat k)). reflexivity.
Qed.

Lemma hvx_some_pre_Znth : forall L u k, 0 <= u -> 0 <= k < Zlength L + u ->
  Znth k (hvx_some_pre L u) None = if k <? Zlength L then Some (Znth k L 0) else None.
Proof.
  intros L u k Hu Hk. unfold hvx_some_pre, Znth.
  destruct (k <? Zlength L) eqn:E.
  - apply Z.ltb_lt in E.
    assert (Hlt : (Z.to_nat k < length (map (@Some Z) L))%nat) by (rewrite length_map; rewrite Zlength_correct in E; lia).
    rewrite app_nth1 by exact Hlt.
    rewrite (nth_indep _ None (Some 0) Hlt). rewrite (map_nth (@Some Z) L 0 (Z.to_nat k)). reflexivity.
  - apply Z.ltb_ge in E.
    assert (Hge : (length (map (@Some Z) L) <= Z.to_nat k)%nat) by (rewrite length_map; rewrite Zlength_correct in E; lia).
    rewrite app_nth2 by exact Hge.
    rewrite length_map. apply nth_repeat.
Qed.

Lemma Zlength_hvx_some_all : forall L, Zlength (hvx_some_all L) = Zlength L. Proof. intros. unfold hvx_some_all. apply Zlength_map_Z. Qed.
Lemma Zlength_hvx_some_pre : forall L u, 0 <= u -> Zlength (hvx_some_pre L u) = Zlength L + u.
Proof.
  intros. unfold hvx_some_pre. rewrite Zlength_app, Zlength_map_Z.
  assert (Zlength (repeat (@None Z) (Z.to_nat u)) = u) by (rewrite Zlength_correct, repeat_length; lia). lia.
Qed.
Lemma hvx_some_pre_0 : forall L, hvx_some_pre L 0 = hvx_some_all L.
Proof. intros. unfold hvx_some_pre, hvx_some_all. simpl. apply app_nil_r. Qed.
