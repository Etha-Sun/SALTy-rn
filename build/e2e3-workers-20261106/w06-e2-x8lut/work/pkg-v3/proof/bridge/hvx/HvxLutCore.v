(* Core lemma for targets/x8-lut-hvx-vlut32-u128.c:
   table re-layout (vror 64 + vshuff(-1), low vector) followed by vlut32/vlut32or 0..7
   equals the byte-wise table lookup.  Uses only the named functions of HvxModel.v. *)
Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From LutSpec Require Import LutSpec.
From HvxL Require Import HvxModel.
Import ListNotations.
Open Scope Z_scope.


(* ---- exact operation order of the target: hvx_lut_vtable / hvx_lut_vy are in HvxModel.v ---- *)
(* whole kernel body for one vector: table at mem TB, input vector vx already loaded *)
Definition hvx_lut_block (TB vx : list Z) : list Z :=
  let vt_lo := hvx_vloadu TB 0 in
  let vt_hi := hvx_vloadu TB 128 in
  let vtable0 := hvx_lut_vtable vt_lo in
  let vtable1 := hvx_lut_vtable vt_hi in
  hvx_lut_vy vtable0 vtable1 vx.

Ltac dm x n :=
  pose proof (Z.div_mod x n ltac:(lia));
  pose proof (Z.mod_pos_bound x n ltac:(lia)).

(* ---- vshuff: index-tracking proof ---- *)
Definition sigma (off k : Z) : Z :=
  if k <? 128 then (if Z.land k off =? 0 then k else 128 + (k - off))
  else (if Z.land (k - 128) off =? 0 then (k - 128) + off else k).

Fixpoint comp (S : list Z) (k : Z) : Z :=
  match S with [] => k | o :: S' => sigma o (comp S' k) end.

Lemma forall_hseq : forall n (P : Z -> bool),
  forallb P (hseq n) = true -> forall i, 0 <= i < n -> P i = true.
Proof.
  intros n P H i Hi. rewrite forallb_forall in H. apply H.
  unfold hseq. apply in_map_iff. exists (Z.to_nat i). split; [lia|].
  apply in_seq. lia.
Qed.

Lemma sigma_ok_check :
  forallb (fun off => forallb (fun k =>
     (if Z.land k off =? 0 then k + off <? 128 else off <=? k)) (hseq 128)) vshuff_offsets = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sigma_range_check :
  forallb (fun off => forallb (fun k => (0 <=? sigma off k) && (sigma off k <? 256)) (hseq 256)) vshuff_offsets = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sigma_ok : forall off k, In off vshuff_offsets -> 0 <= k < 128 ->
  (Z.land k off =? 0 = true -> k + off < 128) /\ (Z.land k off =? 0 = false -> off <= k).
Proof.
  intros off k Hin Hk.
  pose proof sigma_ok_check as H. rewrite forallb_forall in H.
  specialize (H off Hin). cbv beta in H. pose proof (forall_hseq _ _ H k Hk) as H2.
  cbv beta in H2. revert H2.
  destruct (Z.land k off =? 0) eqn:E; intros H2.
  - split; [intros _ | discriminate]. apply Z.ltb_lt in H2. exact H2.
  - split; [discriminate | intros _]. apply Z.leb_le in H2. exact H2.
Qed.

Lemma sigma_range : forall off k, In off vshuff_offsets -> 0 <= k < 256 -> 0 <= sigma off k < 256.
Proof.
  intros off k Hin Hk.
  pose proof sigma_range_check as H. rewrite forallb_forall in H.
  specialize (H off Hin). cbv beta in H. pose proof (forall_hseq _ _ H k Hk) as H2.
  cbv beta in H2. apply andb_prop in H2. destruct H2 as [H3 H4].
  apply Z.leb_le in H3. apply Z.ltb_lt in H4. lia.
Qed.

Lemma stage_lane : forall off a b k, In off vshuff_offsets ->
  Zlength a = 128 -> Zlength b = 128 -> 0 <= k < 256 ->
  Znth k (fst (hvx_vshuff_stage off (a, b)) ++ snd (hvx_vshuff_stage off (a, b))) 0
  = Znth (sigma off k) (a ++ b) 0.
Proof.
  intros off a b k Hin Ha Hb Hk.
  unfold hvx_vshuff_stage, sigma. cbn [fst snd].
  destruct (k <? 128) eqn:E.
  - apply Z.ltb_lt in E.
    rewrite Znth_app1 by (rewrite Zlength_vgen; unfold vwidth; lia).
    rewrite Znth_vgen by (unfold vwidth; lia).
    destruct (Z.land k off =? 0) eqn:E2.
    + rewrite Znth_app1 by lia. reflexivity.
    + destruct (sigma_ok off k Hin ltac:(lia)) as [_ H2]. specialize (H2 E2).
      rewrite Znth_app2 by lia. rewrite Ha. f_equal. lia.
  - apply Z.ltb_ge in E.
    rewrite Znth_app2 by (rewrite Zlength_vgen; unfold vwidth; lia).
    rewrite Zlength_vgen. unfold vwidth at 1.
    rewrite Znth_vgen by (unfold vwidth; lia).
    destruct (Z.land (k - 128) off =? 0) eqn:E2.
    + destruct (sigma_ok off (k - 128) Hin ltac:(lia)) as [H2 _]. specialize (H2 E2).
      assert (Hoff : 0 < off) by (simpl in Hin; lia).
      symmetry. apply Znth_app1. lia.
    + rewrite Znth_app2 by lia. rewrite Ha. f_equal.
Qed.

Lemma comp_range : forall (offs : list Z) k,
  (forall o, In o offs -> In o vshuff_offsets) -> 0 <= k < 256 -> 0 <= comp offs k < 256.
Proof.
  induction offs as [|o offs IH]; intros k Hoffs Hk; simpl.
  - exact Hk.
  - apply sigma_range.
    + apply Hoffs. left. reflexivity.
    + apply IH; [intros o' Ho'; apply Hoffs; right; exact Ho' | exact Hk].
Qed.

Lemma fold_stage_lane : forall (offs : list Z) a b,
  (forall o, In o offs -> In o vshuff_offsets) ->
  Zlength a = 128 -> Zlength b = 128 ->
  Zlength (fst (fold_left (fun p off => hvx_vshuff_stage off p) offs (a, b))) = 128 /\
  Zlength (snd (fold_left (fun p off => hvx_vshuff_stage off p) offs (a, b))) = 128 /\
  forall k, 0 <= k < 256 ->
    Znth k (fst (fold_left (fun p off => hvx_vshuff_stage off p) offs (a, b))
            ++ snd (fold_left (fun p off => hvx_vshuff_stage off p) offs (a, b))) 0
    = Znth (comp offs k) (a ++ b) 0.
Proof.
  induction offs as [|o offs IH]; intros a b Hoffs Ha Hb; simpl.
  - repeat split; auto.
  - assert (Hin : In o vshuff_offsets) by (apply Hoffs; left; reflexivity).
    destruct (IH (fst (hvx_vshuff_stage o (a, b))) (snd (hvx_vshuff_stage o (a, b)))) as [L1 [L2 L3]];
      [intros o' Ho'; apply Hoffs; right; exact Ho' | apply Zlength_vgen | apply Zlength_vgen |].
    repeat split; try assumption.
    intros k Hk.
    rewrite <- (surjective_pairing (hvx_vshuff_stage o (a, b))) in L3.
    rewrite (L3 k Hk).
    rewrite (stage_lane o a b _ Hin Ha Hb).
    + reflexivity.
    + apply comp_range; [intros o' Ho'; apply Hoffs; right; exact Ho' | exact Hk].
Qed.

Lemma comp_check :
  forallb (fun i => comp vshuff_offsets i =? (if Z.even i then i / 2 else 128 + i / 2)) (hseq 128) = true.
Proof. vm_compute. reflexivity. Qed.

(* vshuff(Vu,Vv,-1): low vector interleaves bytes: lo[2k] = Vv[k], lo[2k+1] = Vu[k] *)
Lemma vshuff_lo_m1 : forall vu vv, Zlength vu = 128 -> Zlength vv = 128 -> forall i, 0 <= i < 128 ->
  Znth i (hvx_lo_W (hvx_vshuff vu vv (-1))) 0 = if Z.even i then Znth (i / 2) vv 0 else Znth (i / 2) vu 0.
Proof.
  intros vu vv Hu Hv i Hi. dm i 2.
  assert (Hdef : hvx_vshuff vu vv (-1) =
    fold_left (fun p off => hvx_vshuff_stage off p) vshuff_offsets (vv, vu)) by reflexivity.
  rewrite Hdef.
  destruct (fold_stage_lane vshuff_offsets vv vu) as [L1 [L2 L3]];
    [intros o Ho; exact Ho | exact Hv | exact Hu |].
  pose proof (L3 i ltac:(lia)) as Hl.
  rewrite Znth_app1 in Hl by (rewrite L1; lia).
  unfold hvx_lo_W. rewrite Hl.
  pose proof (forall_hseq _ _ comp_check i Hi) as Hc.
  apply Z.eqb_eq in Hc. rewrite Hc.
  destruct (Z.even i).
  - rewrite Znth_app1 by (rewrite Hv; lia). reflexivity.
  - rewrite Znth_app2 by (rewrite Hv; lia). rewrite Hv. f_equal. lia.
Qed.

Lemma land127 : forall z, 0 <= z < 128 -> Z.land z 127 = z.
Proof.
  intros z Hz. change 127 with (Z.ones 7). rewrite Z.land_ones by lia.
  apply Z.mod_small. change (2 ^ 7) with 128. lia.
Qed.

Lemma hvx_loW_vshuffW : forall vu vv rt, Zlength vu = 128 -> Zlength vv = 128 ->
  hvx_loW (hvx_vshuffW vu vv rt) = hvx_lo_W (hvx_vshuff vu vv rt).
Proof.
  intros. unfold hvx_loW, hvx_vshuffW.
  destruct (hvx_vshuff_length vu vv rt H H0) as [H1 H2].
  rewrite <- H1 at 1. apply sublist_app_exact1.
Qed.

(* the re-laid-out table vector: vtable[2k+b] = vt[k+64b] *)
Lemma hvx_lut_vtable_lane : forall vt, Zlength vt = 128 -> forall m, 0 <= m < 128 ->
  Znth m (hvx_lut_vtable vt) 0 = Znth (m / 2 + 64 * (m mod 2)) vt 0.
Proof.
  intros vt Hvt m Hm. dm m 2. unfold hvx_lut_vtable.
  rewrite hvx_loW_vshuffW by (try assumption; apply hvx_vror_length).
  rewrite (vshuff_lo_m1 (hvx_vror vt 64) vt) by (try assumption; apply hvx_vror_length).
  destruct (Z.even m) eqn:E.
  - assert (Hm2 : m mod 2 = 0) by (apply Z.even_spec in E; destruct E as [q Hq]; lia).
    rewrite Hm2. f_equal. lia.
  - assert (Hm2 : m mod 2 = 1).
    { destruct (Z.eq_dec (m mod 2) 0) as [E0|E0]; [|lia].
      exfalso. assert (Z.even m = true) by (apply Z.even_spec; exists (m / 2); lia). congruence. }
    rewrite Hm2. rewrite hvx_vror_lane by lia.
    rewrite land127 by lia. f_equal.
Qed.

Lemma hvx_lut_vtable_lane_TB : forall TB a, forall m, 0 <= m < 128 ->
  Znth m (hvx_lut_vtable (hvx_vloadu TB a)) 0 = Znth (a + (m / 2 + 64 * (m mod 2))) TB 0.
Proof.
  intros TB a m Hm.
  rewrite hvx_lut_vtable_lane; [ | apply hvx_vloadu_length | exact Hm ].
  rewrite hvx_vloadu_lane.
  - reflexivity.
  - dm m 2. lia.
Qed.

(* ---- single-lane vlut32 ---- *)
Lemma land_E0_check : forallb (fun x => Z.land x 224 =? 32 * (x / 32)) (hseq 256) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma rt_check : forallb (fun r => (Z.shiftl (Z.land r 7) 5 =? 32 * r) && (Z.land (Z.shiftr r 1) 1 =? (r / 2) mod 2)) (hseq 8) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lut32_lane_spec : forall x tbl rt, 0 <= x < 256 -> 0 <= rt < 8 ->
  hvx_lut32_lane x tbl rt =
  if x / 32 =? rt then Znth (2 * (x mod 64) + (rt / 2) mod 2) tbl 0 else 0.
Proof.
  intros x tbl rt Hx Hrt.
  pose proof (forall_hseq _ _ land_E0_check x Hx) as H1. apply Z.eqb_eq in H1.
  pose proof (forall_hseq _ _ rt_check rt Hrt) as H2. apply andb_prop in H2.
  destruct H2 as [H2 H3]. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3.
  unfold hvx_lut32_lane. rewrite H1, H2, H3.
  destruct (32 * (x / 32) =? 32 * rt) eqn:E1; destruct (x / 32 =? rt) eqn:E2; try reflexivity.
  - apply Z.eqb_eq in E1. apply Z.eqb_neq in E2. lia.
  - apply Z.eqb_neq in E1. apply Z.eqb_eq in E2. lia.
Qed.

Lemma lut32_lane_spec2 : forall x tbl rt e, 0 <= x < 256 -> 0 <= rt < 8 -> e = (rt / 2) mod 2 ->
  hvx_lut32_lane x tbl rt =
  if x / 32 =? rt then Znth (2 * (x mod 64) + e) tbl 0 else 0.
Proof. intros. subst e. apply lut32_lane_spec; assumption. Qed.

Lemma hvx_vlut32or_map : forall (f : Z -> Z) X tbl rt,
  hvx_vlut32or (map f X) X tbl rt = map (fun x => Z.lor (f x) (hvx_lut32_lane x tbl rt)) X.
Proof.
  intros. unfold hvx_vlut32or.
  induction X as [|x X IH]; simpl; [reflexivity|].
  f_equal. exact IH.
Qed.

(* ---- core lemma ---- *)
Theorem hvx_lut_core : forall TB X,
  Zlength TB = 256 -> Forall is_byte X ->
  hvx_lut_block TB X = lut_list TB X.
Proof.
  intros TB X HTB HX.
  unfold hvx_lut_block, hvx_lut_vy, lut_list.
  set (T0 := hvx_lut_vtable (hvx_vloadu TB 0)).
  set (T1 := hvx_lut_vtable (hvx_vloadu TB 128)).
  unfold hvx_vlut32 at 1.
  rewrite !hvx_vlut32or_map.
  apply map_ext_in. intros x Hin.
  rewrite Forall_forall in HX. specialize (HX x Hin). unfold is_byte in HX.
  rewrite (lut32_lane_spec2 x T0 0 0) by first [reflexivity | lia].
  rewrite (lut32_lane_spec2 x T0 1 0) by first [reflexivity | lia].
  rewrite (lut32_lane_spec2 x T0 2 1) by first [reflexivity | lia].
  rewrite (lut32_lane_spec2 x T0 3 1) by first [reflexivity | lia].
  rewrite (lut32_lane_spec2 x T1 4 0) by first [reflexivity | lia].
  rewrite (lut32_lane_spec2 x T1 5 0) by first [reflexivity | lia].
  rewrite (lut32_lane_spec2 x T1 6 1) by first [reflexivity | lia].
  rewrite (lut32_lane_spec2 x T1 7 1) by first [reflexivity | lia].
  dm x 32. dm x 64. dm (2 * (x mod 64)) 2. dm (2 * (x mod 64) + 1) 2.
  assert (Hg : 0 <= x / 32 < 8) by lia.
  assert (Hcases : x / 32 = 0 \/ x / 32 = 1 \/ x / 32 = 2 \/ x / 32 = 3 \/
                   x / 32 = 4 \/ x / 32 = 5 \/ x / 32 = 6 \/ x / 32 = 7) by lia.
  assert (Hm : 0 <= 2 * (x mod 64) < 128) by lia.
  assert (Hm1 : 0 <= 2 * (x mod 64) + 1 < 128) by lia.
  subst T0 T1.
  destruct Hcases as [C|[C|[C|[C|[C|[C|[C|C]]]]]]]; rewrite C; simpl Z.eqb; cbv iota;
    rewrite ?Z.add_0_r, ?Z.lor_0_l, ?Z.lor_0_r;
    rewrite hvx_lut_vtable_lane_TB by lia;
    f_equal; lia.
Qed.

(* ---- tail: the last (batch < 128) elements ----
   VX is the full 128-byte vector load at `input` (lanes >= batch are out-of-bounds bytes, arbitrary
   bytes), vy is stored to the 128-byte stack buffer vtail, and the loop copies vtail[0..batch). *)
Lemma hvx_vstore_full : forall vtail v,
  Zlength vtail = 128 -> Zlength v = 128 -> hvx_vstore vtail 0 v = v.
Proof.
  intros vtail v Ht Hv. unfold hvx_vstore.
  assert (Hl : Z.to_nat (0 + vwidth) = length vtail) by (rewrite Zlength_correct in Ht; unfold vwidth; lia).
  rewrite Hl, skipn_all, app_nil_r. reflexivity.
Qed.

Theorem hvx_lut_tail : forall TB VX vtail batch,
  Zlength TB = 256 -> Forall is_byte VX -> Zlength VX = 128 -> Zlength vtail = 128 -> 0 < batch <= 128 ->
  firstn (Z.to_nat batch) (hvx_vstore vtail 0 (hvx_lut_block TB VX))
  = lut_list TB (firstn (Z.to_nat batch) VX).
Proof.
  intros TB VX vtail batch HTB HX HVX Hvt Hb.
  rewrite hvx_lut_core by assumption.
  rewrite hvx_vstore_full by (try assumption; unfold lut_list; rewrite Zlength_map; assumption).
  unfold lut_list. rewrite firstn_map. reflexivity.
Qed.
