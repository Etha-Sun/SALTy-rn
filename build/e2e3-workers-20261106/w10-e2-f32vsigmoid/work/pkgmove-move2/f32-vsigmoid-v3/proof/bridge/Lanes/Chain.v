(* Lane-wise unfolding of the symbolic register lists that QCP produces for the RVV kernel
   (every intrinsic result is (op_list vl args) ++ tail), and the extensionality lemma tying the
   written chunk to sigm_rvv.  Used by the entail / return witnesses of the kernel proof. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From SigLanes Require Import LaneBase RvvLanes RvvLists SigmoidLanes SigmSpec Consts.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- lengths ---- *)
Lemma Zlength_vmap1 : forall f vl X, 0 <= vl -> Zlength (vmap1 f vl X) = vl.
Proof. intros. unfold vmap1. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vmap2 : forall f vl X Y, 0 <= vl -> Zlength (vmap2 f vl X Y) = vl.
Proof. intros. unfold vmap2. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vmap3 : forall f vl X Y M, 0 <= vl -> Zlength (vmap3 f vl X Y M) = vl.
Proof. intros. unfold vmap3. apply Zlength_vgen; lia. Qed.

Lemma Zlength_vle32_list : forall vl L, 0 <= vl -> Zlength (vle32_list vl L) = vl.
Proof. intros. unfold vle32_list. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vfadd_vv_list : forall vl X Y, 0 <= vl -> Zlength (vfadd_vv_list vl X Y) = vl.
Proof. intros. unfold vfadd_vv_list. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vfadd_vf_list : forall vl X s, 0 <= vl -> Zlength (vfadd_vf_list vl X s) = vl.
Proof. intros. unfold vfadd_vf_list. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vfsub_vf_list : forall vl X s, 0 <= vl -> Zlength (vfsub_vf_list vl X s) = vl.
Proof. intros. unfold vfsub_vf_list. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vfrsub_vf_list : forall vl X s, 0 <= vl -> Zlength (vfrsub_vf_list vl X s) = vl.
Proof. intros. unfold vfrsub_vf_list. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vfmul_vv_list : forall vl X Y, 0 <= vl -> Zlength (vfmul_vv_list vl X Y) = vl.
Proof. intros. unfold vfmul_vv_list. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vfmul_vf_list : forall vl X s, 0 <= vl -> Zlength (vfmul_vf_list vl X s) = vl.
Proof. intros. unfold vfmul_vf_list. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vfdiv_vv_list : forall vl X Y, 0 <= vl -> Zlength (vfdiv_vv_list vl X Y) = vl.
Proof. intros. unfold vfdiv_vv_list. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vor_vx_list : forall vl X s, 0 <= vl -> Zlength (vor_vx_list vl X s) = vl.
Proof. intros. unfold vor_vx_list. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vsll_vx_list : forall vl X s, 0 <= vl -> Zlength (vsll_vx_list vl X s) = vl.
Proof. intros. unfold vsll_vx_list. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vmflt_vf_list : forall vl X s, 0 <= vl -> Zlength (vmflt_vf_list vl X s) = vl.
Proof. intros. unfold vmflt_vf_list. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vmslt_vx_list : forall vl X s, 0 <= vl -> Zlength (vmslt_vx_list vl X s) = vl.
Proof. intros. unfold vmslt_vx_list. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vfmerge_vfm_list : forall vl X s M, 0 <= vl -> Zlength (vfmerge_vfm_list vl X s M) = vl.
Proof. intros. unfold vfmerge_vfm_list. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vmerge_vvm_list : forall vl X Y M, 0 <= vl -> Zlength (vmerge_vvm_list vl X Y M) = vl.
Proof. intros. unfold vmerge_vvm_list. apply Zlength_vmap3; lia. Qed.
Lemma Zlength_vse32_list : forall vl V, 0 <= vl -> Zlength (vse32_list vl V) = vl.
Proof. intros. unfold vse32_list. apply Zlength_vgen; lia. Qed.

Lemma Zlength_vreinterpret_f32_u32_list : forall X, Zlength (vreinterpret_f32_u32_list X) = Zlength X.
Proof. intros. unfold vreinterpret_f32_u32_list. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma Zlength_vreinterpret_u32_f32_list : forall X, Zlength (vreinterpret_u32_f32_list X) = Zlength X.
Proof. intros. unfold vreinterpret_u32_f32_list. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma Zlength_vreinterpret_f32_i32_list : forall X, Zlength (vreinterpret_f32_i32_list X) = Zlength X.
Proof. intros. unfold vreinterpret_f32_i32_list. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Create HintDb zlen.
#[global] Hint Rewrite (@Zlength_app Z) Zlength_vreinterpret_f32_u32_list Zlength_vreinterpret_u32_f32_list
  Zlength_vreinterpret_f32_i32_list : zlen.
#[global] Hint Rewrite Zlength_vle32_list Zlength_vfadd_vv_list Zlength_vfadd_vf_list Zlength_vfsub_vf_list
  Zlength_vfrsub_vf_list Zlength_vfmul_vv_list Zlength_vfmul_vf_list Zlength_vfdiv_vv_list Zlength_vor_vx_list
  Zlength_vsll_vx_list Zlength_vmflt_vf_list Zlength_vmslt_vx_list Zlength_vfmerge_vfm_list
  Zlength_vmerge_vvm_list Zlength_vse32_list using lia : zlen.

(* ---- lane-wise values ---- *)
Lemma Znth_app_vgen : forall {A : Type} vl (g : Z -> A) (T : list A) j d,
  0 <= j < vl -> Znth j (vgen vl g ++ T) d = g j.
Proof. intros. rewrite app_Znth1 by (rewrite Zlength_vgen; lia). apply Znth_vgen; lia. Qed.

Lemma Znth_map_gen : forall (f : Z -> Z) (L : list Z) j d d',
  0 <= j < Zlength L -> Znth j (map f L) d = f (Znth j L d').
Proof.
  intros f L j d d' H. unfold Znth.
  assert (Hn : (Z.to_nat j < length L)%nat) by (rewrite Zlength_correct in H; lia).
  rewrite (nth_indep (map f L) d (f d')) by (rewrite length_map; assumption).
  rewrite map_nth. reflexivity.
Qed.

Lemma Znth_vle32 : forall vl L T j,
  0 <= j < vl -> Znth j (vle32_list vl L ++ T) 0 = bits32 (Znth j L (of32 0)).
Proof. intros. unfold vle32_list. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfadd_vv : forall vl X Y T j, 0 <= j < vl ->
  Znth j (vfadd_vv_list vl X Y ++ T) 0 = bits32 (rvv_vfadd_vv (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold vfadd_vv_list, vmap2. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfadd_vf : forall vl X s T j, 0 <= j < vl ->
  Znth j (vfadd_vf_list vl X s ++ T) 0 = bits32 (rvv_vfadd_vf (of32 (Znth j X 0)) s).
Proof. intros. unfold vfadd_vf_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfsub_vf : forall vl X s T j, 0 <= j < vl ->
  Znth j (vfsub_vf_list vl X s ++ T) 0 = bits32 (rvv_vfsub_vf (of32 (Znth j X 0)) s).
Proof. intros. unfold vfsub_vf_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfrsub_vf : forall vl X s T j, 0 <= j < vl ->
  Znth j (vfrsub_vf_list vl X s ++ T) 0 = bits32 (rvv_vfrsub_vf (of32 (Znth j X 0)) s).
Proof. intros. unfold vfrsub_vf_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfmul_vv : forall vl X Y T j, 0 <= j < vl ->
  Znth j (vfmul_vv_list vl X Y ++ T) 0 = bits32 (rvv_vfmul_vv (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold vfmul_vv_list, vmap2. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfmul_vf : forall vl X s T j, 0 <= j < vl ->
  Znth j (vfmul_vf_list vl X s ++ T) 0 = bits32 (rvv_vfmul_vf (of32 (Znth j X 0)) s).
Proof. intros. unfold vfmul_vf_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfdiv_vv : forall vl X Y T j, 0 <= j < vl ->
  Znth j (vfdiv_vv_list vl X Y ++ T) 0 = bits32 (rvv_vfdiv_vv (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold vfdiv_vv_list, vmap2. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vor_vx : forall vl X s T j, 0 <= j < vl ->
  Znth j (vor_vx_list vl X s ++ T) 0 = rvv_vor_vx (Znth j X 0) s.
Proof. intros. unfold vor_vx_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vsll_vx : forall vl X s T j, 0 <= j < vl ->
  Znth j (vsll_vx_list vl X s ++ T) 0 = rvv_vsll_vx (Znth j X 0) s.
Proof. intros. unfold vsll_vx_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vmflt_vf : forall vl X s T j, 0 <= j < vl ->
  Znth j (vmflt_vf_list vl X s ++ T) 0 = b2z (rvv_vmflt_vf (of32 (Znth j X 0)) s).
Proof. intros. unfold vmflt_vf_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vmslt_vx : forall vl X s T j, 0 <= j < vl ->
  Znth j (vmslt_vx_list vl X s ++ T) 0 = b2z (rvv_vmslt_vx (Znth j X 0) s).
Proof. intros. unfold vmslt_vx_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfmerge_vfm : forall vl X s M T j, 0 <= j < vl ->
  Znth j (vfmerge_vfm_list vl X s M ++ T) 0 =
  bits32 (rvv_vfmerge_vfm (of32 (Znth j X 0)) s (negb (Z.eqb (Znth j M 0) 0))).
Proof. intros. unfold vfmerge_vfm_list, vmap2. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vmerge_vvm : forall vl X Y M T j, 0 <= j < vl ->
  Znth j (vmerge_vvm_list vl X Y M ++ T) 0 =
  bits32 (rvv_vmerge_vvm (of32 (Znth j X 0)) (of32 (Znth j Y 0)) (negb (Z.eqb (Znth j M 0) 0))).
Proof. intros. unfold vmerge_vvm_list, vmap3. rewrite Znth_app_vgen by lia. reflexivity. Qed.

Lemma Znth_reint_f32_u32 : forall Y T j, 0 <= j < Zlength Y ->
  Znth j (vreinterpret_f32_u32_list (Y ++ T)) 0 = rvv_reinterpret_f32_u32 (of32 (Znth j (Y ++ T) 0)).
Proof.
  intros. unfold vreinterpret_f32_u32_list.
  rewrite (Znth_map_gen _ _ j 0 0) by (rewrite Zlength_app; pose proof (Zlength_nonneg T); lia).
  reflexivity.
Qed.
Lemma Znth_reint_u32_f32 : forall Y T j, 0 <= j < Zlength Y ->
  Znth j (vreinterpret_u32_f32_list (Y ++ T)) 0 = bits32 (rvv_reinterpret_u32_f32 (Znth j (Y ++ T) 0)).
Proof.
  intros. unfold vreinterpret_u32_f32_list.
  rewrite (Znth_map_gen _ _ j 0 0) by (rewrite Zlength_app; pose proof (Zlength_nonneg T); lia).
  reflexivity.
Qed.
Lemma Znth_reint_f32_i32 : forall Y T j, 0 <= j < Zlength Y ->
  Znth j (vreinterpret_f32_i32_list (Y ++ T)) 0 = rvv_reinterpret_f32_i32 (of32 (Znth j (Y ++ T) 0)).
Proof.
  intros. unfold vreinterpret_f32_i32_list.
  rewrite (Znth_map_gen _ _ j 0 0) by (rewrite Zlength_app; pose proof (Zlength_nonneg T); lia).
  reflexivity.
Qed.

Lemma negb_eqb_b2z : forall b, negb (Z.eqb (b2z b) 0) = b.
Proof. intros [|]; reflexivity. Qed.

Create HintDb znth.
#[global] Hint Rewrite Znth_vle32 Znth_vfadd_vv Znth_vfadd_vf Znth_vfsub_vf Znth_vfrsub_vf Znth_vfmul_vv
  Znth_vfmul_vf Znth_vfdiv_vv Znth_vor_vx Znth_vsll_vx Znth_vmflt_vf Znth_vmslt_vx Znth_vfmerge_vfm
  Znth_vmerge_vvm using lia : znth.
#[global] Hint Rewrite Znth_reint_f32_u32 Znth_reint_u32_f32 Znth_reint_f32_i32
  using (autorewrite with zlen; lia) : znth.
#[global] Hint Rewrite negb_eqb_b2z of32_bits32 real_one real_magic real_log2e real_c5 real_c4 real_c3 real_c2
  real_c1 real_ln2_hi real_ln2_lo real_cutoff real_zero : znth.

Lemma Znth_map_poly : forall {A B : Type} (f : A -> B) (L : list A) j (d : B) (d' : A),
  0 <= j < Zlength L -> Znth j (map f L) d = f (Znth j L d').
Proof.
  intros A B f L j d d' H. unfold Znth.
  assert (Hn : (Z.to_nat j < length L)%nat) by (rewrite Zlength_correct in H; lia).
  rewrite (nth_indep (map f L) d (f d')) by (rewrite length_map; assumption).
  rewrite map_nth. reflexivity.
Qed.

(* extensionality: a written chunk equals sigm_rvv of the source slice if it does lane-wise *)
Lemma chunk_ext : forall r (V : list Z) S, 0 <= r -> Zlength S = r ->
  (forall j, 0 <= j < r -> of32 (Znth j V 0) = rvv_lane (Znth j S (of32 0))) ->
  vse32_list r V = sigm_rvv S.
Proof.
  intros r V S Hr HS H. apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - unfold sigm_rvv. rewrite Zlength_vse32_list by lia. rewrite !Zlength_correct, length_map. rewrite Zlength_correct in HS. lia.
  - intros j Hj. rewrite Zlength_vse32_list in Hj by lia.
    unfold vse32_list. rewrite Znth_vgen by lia.
    unfold sigm_rvv. rewrite (Znth_map_poly rvv_lane S j (of32 0) (of32 0)) by lia.
    apply H; lia.
Qed.

Lemma chain_pure : forall (A : list fp32) k r k' (V : list Z),
  0 <= k -> 0 <= r -> k' = k + r -> k' <= Zlength A ->
  (forall j, 0 <= j < r -> of32 (Znth j V 0) = rvv_lane (Znth (j + k) A (of32 0))) ->
  sigm_rvv (sublist 0 k A) ++ vse32_list r V = sigm_rvv (sublist 0 k' A).
Proof.
  intros A k r k' V Hk Hr Hk' HA H. subst k'.
  rewrite (sublist_split 0 (k + r) k A) by lia.
  unfold sigm_rvv at 2. rewrite map_app. fold (sigm_rvv (sublist 0 k A)).
  f_equal. fold (sigm_rvv (sublist k (k + r) A)).
  apply chunk_ext; [lia | rewrite Zlength_sublist; lia |].
  intros j Hj. rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
  apply H; lia.
Qed.

#[global] Hint Rewrite (@Znth_sublist fp32 (of32 0)) using lia : znth.

Lemma sublist_sublist : forall {A : Type} (d : A) (l : list A) a b c e,
  0 <= c -> 0 <= a <= b -> b <= e - c -> e <= Zlength l ->
  sublist a b (sublist c e l) = sublist (a + c) (b + c) l.
Proof.
  intros A d l a b c e Hc Hab Hbe He.
  assert (Hl1 : Zlength (sublist c e l) = e - c) by (apply Zlength_sublist; lia).
  assert (Hl2 : Zlength (sublist a b (sublist c e l)) = b - a) by (apply Zlength_sublist; lia).
  assert (Hl3 : Zlength (sublist (a + c) (b + c) l) = b - a) by (rewrite Zlength_sublist; lia).
  apply (proj2 (list_eq_ext _ _ d)). split; [lia|].
  intros i Hi. rewrite Hl2 in Hi.
  rewrite (Znth_sublist d a i b) by lia.
  rewrite (Znth_sublist d c (i + a) e) by lia.
  rewrite (Znth_sublist d (a + c) i (b + c)) by lia.
  f_equal. lia.
Qed.
