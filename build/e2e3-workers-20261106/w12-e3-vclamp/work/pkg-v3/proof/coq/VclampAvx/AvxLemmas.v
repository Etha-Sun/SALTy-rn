(* Byte-lane algebra of the AVX2 vclamp proofs: load / max / min / set1 / store / shifts on the word-list registers. *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VclampAvx.AvxModel.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope Z_scope.
Import ListNotations.

(* ---- single word <-> bytes ---- *)
Lemma u8of_range : forall x, 0 <= u8of x < 256.
Proof. intros. unfold u8of. apply Z.mod_pos_bound. lia. Qed.

Lemma s8of_range : forall x, -128 <= s8of x <= 127.
Proof. intros. unfold s8of. pose proof (Z.mod_pos_bound (x + 128) 256 ltac:(lia)). lia. Qed.

Lemma s8of_id : forall x, -128 <= x <= 127 -> s8of x = x.
Proof. intros. unfold s8of. replace ((x + 128) mod 256) with (x + 128) by (symmetry; apply Z.mod_small; lia). lia. Qed.

Lemma u8of_id : forall x, 0 <= x < 256 -> u8of x = x.
Proof. intros. unfold u8of. apply Z.mod_small. lia. Qed.

Lemma s8of_u8of : forall x, s8of (u8of x) = s8of x.
Proof. intros. unfold s8of, u8of. rewrite <- Zplus_mod_idemp_l with (a := x mod 256). rewrite Zmod_mod. rewrite Zplus_mod_idemp_l. reflexivity. Qed.

Lemma w_of_bytes_range : forall a b c d, 0 <= w_of_bytes a b c d < 4294967296.
Proof.
  intros. unfold w_of_bytes.
  pose proof (u8of_range a). pose proof (u8of_range b). pose proof (u8of_range c). pose proof (u8of_range d). lia.
Qed.

Lemma wbyte0 : forall a b c d, wbyte (w_of_bytes a b c d) 0 = u8of a.
Proof.
  intros. unfold wbyte. change (256 ^ 0) with 1. rewrite Z.div_1_r. unfold w_of_bytes.
  pose proof (u8of_range a). pose proof (u8of_range b). pose proof (u8of_range c). pose proof (u8of_range d).
  set (ua := u8of a) in *. set (ub := u8of b) in *. set (uc := u8of c) in *. set (ud := u8of d) in *.
  replace (ua + 256 * ub + 65536 * uc + 16777216 * ud) with (ua + (ub + 256 * uc + 65536 * ud) * 256) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma wbyte1 : forall a b c d, wbyte (w_of_bytes a b c d) 1 = u8of b.
Proof.
  intros. unfold wbyte. change (256 ^ 1) with 256. unfold w_of_bytes.
  pose proof (u8of_range a). pose proof (u8of_range b). pose proof (u8of_range c). pose proof (u8of_range d).
  set (ua := u8of a) in *. set (ub := u8of b) in *. set (uc := u8of c) in *. set (ud := u8of d) in *.
  replace (ua + 256 * ub + 65536 * uc + 16777216 * ud) with (ua + (ub + 256 * uc + 65536 * ud) * 256) by lia.
  rewrite Z.div_add by lia. rewrite (Z.div_small ua 256) by lia. rewrite Z.add_0_l.
  replace (ub + 256 * uc + 65536 * ud) with (ub + (uc + 256 * ud) * 256) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma wbyte2 : forall a b c d, wbyte (w_of_bytes a b c d) 2 = u8of c.
Proof.
  intros. unfold wbyte. change (256 ^ 2) with 65536. unfold w_of_bytes.
  pose proof (u8of_range a). pose proof (u8of_range b). pose proof (u8of_range c). pose proof (u8of_range d).
  set (ua := u8of a) in *. set (ub := u8of b) in *. set (uc := u8of c) in *. set (ud := u8of d) in *.
  replace (ua + 256 * ub + 65536 * uc + 16777216 * ud) with ((ua + 256 * ub) + (uc + 256 * ud) * 65536) by lia.
  rewrite Z.div_add by lia. rewrite (Z.div_small (ua + 256 * ub) 65536) by lia. rewrite Z.add_0_l.
  replace (uc + 256 * ud) with (uc + ud * 256) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma wbyte3 : forall a b c d, wbyte (w_of_bytes a b c d) 3 = u8of d.
Proof.
  intros. unfold wbyte. change (256 ^ 3) with 16777216. unfold w_of_bytes.
  pose proof (u8of_range a). pose proof (u8of_range b). pose proof (u8of_range c). pose proof (u8of_range d).
  set (ua := u8of a) in *. set (ub := u8of b) in *. set (uc := u8of c) in *. set (ud := u8of d) in *.
  replace (ua + 256 * ub + 65536 * uc + 16777216 * ud) with ((ua + 256 * ub + 65536 * uc) + ud * 16777216) by lia.
  rewrite Z.div_add by lia. rewrite (Z.div_small (ua + 256 * ub + 65536 * uc) 16777216) by lia. rewrite Z.add_0_l.
  apply Z.mod_small. lia.
Qed.

Lemma wbyte_range : forall w k, 0 <= wbyte w k < 256.
Proof. intros. unfold wbyte. apply Z.mod_pos_bound. lia. Qed.

(* byte k of the word list as a function of word index and byte-in-word *)
Lemma avx_byte_s_def : forall V k, avx_byte_s V k = s8of (wbyte (Znth (k / 4) V 0) (k mod 4)).
Proof. reflexivity. Qed.

Lemma byte_split : forall k, 0 <= k -> k = 4 * (k / 4) + k mod 4 /\ 0 <= k mod 4 < 4.
Proof. intros. pose proof (Z.div_mod k 4 ltac:(lia)). pose proof (Z.mod_pos_bound k 4 ltac:(lia)). lia. Qed.

(* the four byte selectors of a packed word, indexed by the byte-in-word j *)
Definition bsel (a b c d j : Z) : Z := if j =? 0 then a else if j =? 1 then b else if j =? 2 then c else d.

Lemma wbyte_pack : forall a b c d j, 0 <= j < 4 -> wbyte (w_of_bytes a b c d) j = u8of (bsel a b c d j).
Proof.
  intros a b c d j Hj.
  assert (H : j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia.
  destruct H as [E|[E|[E|E]]]; subst j; [rewrite wbyte0|rewrite wbyte1|rewrite wbyte2|rewrite wbyte3]; reflexivity.
Qed.

(* ---- loads ---- *)
Lemma Zlength_loadu256 : forall T i, Zlength (avx_loadu_i256 T i) = 8.
Proof. intros. unfold avx_loadu_i256. apply Zlength_vgen. lia. Qed.
Lemma Zlength_loadu128 : forall T i, Zlength (avx_loadu_i128 T i) = 4.
Proof. intros. unfold avx_loadu_i128. apply Zlength_vgen. lia. Qed.
Lemma Zlength_set1 : forall v, Zlength (avx_set1_epi8 v) = 8.
Proof. intros. unfold avx_set1_epi8. apply Zlength_vgen. lia. Qed.
Lemma Zlength_cast : forall X, Zlength (avx_cast256_128 X) = 4.
Proof. intros. unfold avx_cast256_128. apply Zlength_vgen. lia. Qed.

Lemma bsel_load : forall T i k, 0 <= k ->
  bsel (Znth (i + 4 * (k / 4)) T 0) (Znth (i + 4 * (k / 4) + 1) T 0) (Znth (i + 4 * (k / 4) + 2) T 0)
       (Znth (i + 4 * (k / 4) + 3) T 0) (k mod 4) = Znth (i + k) T 0.
Proof.
  intros. destruct (byte_split k H) as [E Hr].
  assert (Hj : k mod 4 = 0 \/ k mod 4 = 1 \/ k mod 4 = 2 \/ k mod 4 = 3) by lia.
  unfold bsel. destruct Hj as [Hj|[Hj|[Hj|Hj]]]; rewrite Hj; cbn [Z.eqb Pos.eqb]; f_equal; lia.
Qed.

Lemma byte_loadu256_s : forall T i k, 0 <= k < 32 -> avx_byte_s (avx_loadu_i256 T i) k = s8of (Znth (i + k) T 0).
Proof.
  intros. unfold avx_byte_s, avx_loadu_i256. destruct (byte_split k ltac:(lia)) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia).
  unfold avx_word_of. rewrite wbyte_pack by lia. rewrite s8of_u8of. rewrite bsel_load by lia. reflexivity.
Qed.

Lemma byte_loadu128_s : forall T i k, 0 <= k < 16 -> avx_byte_s (avx_loadu_i128 T i) k = s8of (Znth (i + k) T 0).
Proof.
  intros. unfold avx_byte_s, avx_loadu_i128. destruct (byte_split k ltac:(lia)) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia).
  unfold avx_word_of. rewrite wbyte_pack by lia. rewrite s8of_u8of. rewrite bsel_load by lia. reflexivity.
Qed.

Lemma byte_loadu256_u : forall T i k, 0 <= k < 32 -> avx_byte_u (avx_loadu_i256 T i) k = u8of (Znth (i + k) T 0).
Proof.
  intros. unfold avx_byte_u, avx_loadu_i256. destruct (byte_split k ltac:(lia)) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia).
  unfold avx_word_of. rewrite wbyte_pack by lia. rewrite u8of_id by (apply u8of_range). rewrite bsel_load by lia. reflexivity.
Qed.

Lemma byte_loadu128_u : forall T i k, 0 <= k < 16 -> avx_byte_u (avx_loadu_i128 T i) k = u8of (Znth (i + k) T 0).
Proof.
  intros. unfold avx_byte_u, avx_loadu_i128. destruct (byte_split k ltac:(lia)) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia).
  unfold avx_word_of. rewrite wbyte_pack by lia. rewrite u8of_id by (apply u8of_range). rewrite bsel_load by lia. reflexivity.
Qed.

(* ---- set1 / cast ---- *)
Lemma byte_set1_s : forall v k, 0 <= k < 32 -> avx_byte_s (avx_set1_epi8 v) k = s8of v.
Proof.
  intros. unfold avx_byte_s, avx_set1_epi8. destruct (byte_split k ltac:(lia)) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia).
  rewrite wbyte_pack by lia. rewrite s8of_u8of. unfold bsel. destruct (k mod 4 =? 0), (k mod 4 =? 1), (k mod 4 =? 2); reflexivity.
Qed.

Lemma byte_set1_u : forall v k, 0 <= k < 32 -> avx_byte_u (avx_set1_epi8 v) k = u8of v.
Proof.
  intros. unfold avx_byte_u, avx_set1_epi8. destruct (byte_split k ltac:(lia)) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia).
  rewrite wbyte_pack by lia. rewrite u8of_id by (apply u8of_range). unfold bsel. destruct (k mod 4 =? 0), (k mod 4 =? 1), (k mod 4 =? 2); reflexivity.
Qed.

Lemma byte_cast_s : forall X k, 0 <= k < 16 -> avx_byte_s (avx_cast256_128 X) k = avx_byte_s X k.
Proof.
  intros. unfold avx_byte_s, avx_cast256_128. destruct (byte_split k ltac:(lia)) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia). reflexivity.
Qed.

Lemma byte_cast_u : forall X k, 0 <= k < 16 -> avx_byte_u (avx_cast256_128 X) k = avx_byte_u X k.
Proof.
  intros. unfold avx_byte_u, avx_cast256_128. destruct (byte_split k ltac:(lia)) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia). reflexivity.
Qed.

(* ---- max / min ---- *)
Lemma bsel_idx : forall (F : Z -> Z) j, 0 <= j < 4 -> bsel (F 0) (F 1) (F 2) (F 3) j = F j.
Proof.
  intros F j Hj. assert (H : j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia.
  destruct H as [E|[E|[E|E]]]; subst j; reflexivity.
Qed.

Lemma byte_map2_s : forall f X Y k, (forall a b, -128 <= a <= 127 -> -128 <= b <= 127 -> -128 <= f a b <= 127) ->
  0 <= k -> k < 4 * Zlength X ->
  avx_byte_s (vgen (fun j => w_map2_s f (Znth j X 0) (Znth j Y 0)) (Zlength X)) k
  = f (avx_byte_s X k) (avx_byte_s Y k).
Proof.
  intros f X Y k Hf Hk Hk2. unfold avx_byte_s. destruct (byte_split k Hk) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia).
  unfold w_map2_s. rewrite wbyte_pack by lia. rewrite s8of_u8of. rewrite s8of_id.
  - exact (bsel_idx (fun j => f (s8of (wbyte (Znth (k / 4) X 0) j)) (s8of (wbyte (Znth (k / 4) Y 0) j))) (k mod 4) Hr).
  - unfold bsel. destruct (k mod 4 =? 0), (k mod 4 =? 1), (k mod 4 =? 2); apply Hf; apply s8of_range.
Qed.

Lemma byte_map2_u : forall f X Y k, (forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= f a b < 256) ->
  0 <= k -> k < 4 * Zlength X ->
  avx_byte_u (vgen (fun j => w_map2_u f (Znth j X 0) (Znth j Y 0)) (Zlength X)) k
  = f (avx_byte_u X k) (avx_byte_u Y k).
Proof.
  intros f X Y k Hf Hk Hk2. unfold avx_byte_u. destruct (byte_split k Hk) as [E Hr].
  rewrite Znth_vgen by (pose proof (Z.div_mod k 4); lia).
  unfold w_map2_u. rewrite wbyte_pack by lia.
  rewrite (u8of_id (u8of _)) by apply u8of_range.
  rewrite (u8of_id (wbyte (Znth (k / 4) X 0) (k mod 4))) by apply wbyte_range.
  rewrite (u8of_id (wbyte (Znth (k / 4) Y 0) (k mod 4))) by apply wbyte_range.
  rewrite u8of_id.
  - exact (bsel_idx (fun j => f (wbyte (Znth (k / 4) X 0) j) (wbyte (Znth (k / 4) Y 0) j)) (k mod 4) Hr).
  - unfold bsel. destruct (k mod 4 =? 0), (k mod 4 =? 1), (k mod 4 =? 2); apply Hf; apply wbyte_range.
Qed.

Lemma Zlength_max_s : forall X Y, Zlength (avx_max_epi8 X Y) = Zlength X.
Proof. intros. unfold avx_max_epi8. apply Zlength_vgen. apply Zlength_nonneg. Qed.
Lemma Zlength_min_s : forall X Y, Zlength (avx_min_epi8 X Y) = Zlength X.
Proof. intros. unfold avx_min_epi8. apply Zlength_vgen. apply Zlength_nonneg. Qed.
Lemma Zlength_max_u : forall X Y, Zlength (avx_max_epu8 X Y) = Zlength X.
Proof. intros. unfold avx_max_epu8. apply Zlength_vgen. apply Zlength_nonneg. Qed.
Lemma Zlength_min_u : forall X Y, Zlength (avx_min_epu8 X Y) = Zlength X.
Proof. intros. unfold avx_min_epu8. apply Zlength_vgen. apply Zlength_nonneg. Qed.

Lemma byte_max_s : forall X Y k, 0 <= k < 4 * Zlength X ->
  avx_byte_s (avx_max_epi8 X Y) k = Z.max (avx_byte_s X k) (avx_byte_s Y k).
Proof. intros. unfold avx_max_epi8. apply byte_map2_s; [intros; lia|lia|lia]. Qed.
Lemma byte_min_s : forall X Y k, 0 <= k < 4 * Zlength X ->
  avx_byte_s (avx_min_epi8 X Y) k = Z.min (avx_byte_s X k) (avx_byte_s Y k).
Proof. intros. unfold avx_min_epi8. apply byte_map2_s; [intros; lia|lia|lia]. Qed.
Lemma byte_max_u : forall X Y k, 0 <= k < 4 * Zlength X ->
  avx_byte_u (avx_max_epu8 X Y) k = Z.max (avx_byte_u X k) (avx_byte_u Y k).
Proof. intros. unfold avx_max_epu8. apply byte_map2_u; [intros; lia|lia|lia]. Qed.
Lemma byte_min_u : forall X Y k, 0 <= k < 4 * Zlength X ->
  avx_byte_u (avx_min_epu8 X Y) k = Z.min (avx_byte_u X k) (avx_byte_u Y k).
Proof. intros. unfold avx_min_epu8. apply byte_map2_u; [intros; lia|lia|lia]. Qed.

(* ---- the clamp pipelines of the 256-bit and 128-bit paths (signed) ---- *)
Section Clamp_s.
Variables (T : list Z) (lo hi i : Z).
Hypothesis HT : forall j, -128 <= Znth j T 0 <= 127.
Hypothesis Hlo : -128 <= lo <= 127.
Hypothesis Hhi : -128 <= hi <= 127.

Lemma byte_clampMM256_s : forall k, 0 <= k < 32 ->
  avx_byte_s (avx_min_epi8 (avx_max_epi8 (avx_loadu_i256 T i) (avx_set1_epi8 lo)) (avx_set1_epi8 hi)) k
  = clampMM (Znth (i + k) T 0) lo hi.
Proof.
  intros k Hk. rewrite byte_min_s by (rewrite Zlength_max_s, Zlength_loadu256; lia).
  rewrite byte_max_s by (rewrite Zlength_loadu256; lia).
  rewrite byte_loadu256_s, byte_set1_s, byte_set1_s by lia.
  rewrite !s8of_id by first [apply HT | lia]. unfold clampMM. reflexivity.
Qed.

Lemma byte_clampmM256_s : forall k, 0 <= k < 32 ->
  avx_byte_s (avx_max_epi8 (avx_min_epi8 (avx_loadu_i256 T i) (avx_set1_epi8 hi)) (avx_set1_epi8 lo)) k
  = clampmM (Znth (i + k) T 0) lo hi.
Proof.
  intros k Hk. rewrite byte_max_s by (rewrite Zlength_min_s, Zlength_loadu256; lia).
  rewrite byte_min_s by (rewrite Zlength_loadu256; lia).
  rewrite byte_loadu256_s, byte_set1_s, byte_set1_s by lia.
  rewrite !s8of_id by first [apply HT | lia]. unfold clampmM. reflexivity.
Qed.

Lemma byte_clampmM128_s : forall k, 0 <= k < 16 ->
  avx_byte_s (avx_max_epi8 (avx_min_epi8 (avx_loadu_i128 T i) (avx_cast256_128 (avx_set1_epi8 hi))) (avx_cast256_128 (avx_set1_epi8 lo))) k
  = clampmM (Znth (i + k) T 0) lo hi.
Proof.
  intros k Hk. rewrite byte_max_s by (rewrite Zlength_min_s, Zlength_loadu128; lia).
  rewrite byte_min_s by (rewrite Zlength_loadu128; lia).
  rewrite byte_loadu128_s, byte_cast_s, byte_cast_s, byte_set1_s, byte_set1_s by lia.
  rewrite !s8of_id by first [apply HT | lia]. unfold clampmM. reflexivity.
Qed.

Lemma store_clampMM256_s : forall n, 0 <= n <= 32 ->
  avx_store_bytes_s (avx_min_epi8 (avx_max_epi8 (avx_loadu_i256 T i) (avx_set1_epi8 lo)) (avx_set1_epi8 hi)) n
  = vgen (fun k => clampMM (Znth (i + k) T 0) lo hi) n.
Proof. intros. unfold avx_store_bytes_s. apply vgen_ext. intros k Hk. apply byte_clampMM256_s. lia. Qed.

Lemma store_clampmM256_s : forall n, 0 <= n <= 32 ->
  avx_store_bytes_s (avx_max_epi8 (avx_min_epi8 (avx_loadu_i256 T i) (avx_set1_epi8 hi)) (avx_set1_epi8 lo)) n
  = vgen (fun k => clampmM (Znth (i + k) T 0) lo hi) n.
Proof. intros. unfold avx_store_bytes_s. apply vgen_ext. intros k Hk. apply byte_clampmM256_s. lia. Qed.

Lemma store_clampmM128_s : forall n, 0 <= n <= 16 ->
  avx_store_bytes_s (avx_max_epi8 (avx_min_epi8 (avx_loadu_i128 T i) (avx_cast256_128 (avx_set1_epi8 hi))) (avx_cast256_128 (avx_set1_epi8 lo))) n
  = vgen (fun k => clampmM (Znth (i + k) T 0) lo hi) n.
Proof. intros. unfold avx_store_bytes_s. apply vgen_ext. intros k Hk. apply byte_clampmM128_s. lia. Qed.
End Clamp_s.
