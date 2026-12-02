(* VmcStep: separation-logic step lemmas for the two stores of one channel tile (RVV, lane list = vm_vec). *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
From VektoRvv Require Import RvvModel.
Require Import Vmc.VmcSpec Vmc.VmcMem Vmc.VmcLists.

(* the vector stored by vse32 is the lane list of vm_vec (the register tail beyond vl does not matter) *)
Lemma vse_vm_vec_len : forall X W lo hi isf r j0 vl T, 0 <= vl ->
  Zlength (rv_vse_f32_list vl (vm_vec X W lo hi isf r j0 vl ++ T)) = vl.
Proof. intros. unfold rv_vse_f32_list. apply Zlength_vgen. lia. Qed.

Lemma vse_vm_vec_nth : forall X W lo hi isf r j0 vl T u, 0 <= u < vl ->
  Znth u (rv_vse_f32_list vl (vm_vec X W lo hi isf r j0 vl ++ T)) fz = vm_val X W lo hi isf r (j0 + u).
Proof.
  intros X W lo hi isf r j0 vl T u Hu.
  unfold rv_vse_f32_list. rewrite Znth_vgen by lia.
  unfold vm_vec. rewrite app_Znth1.
  - rewrite Znth_vgen by lia. unfold vm_val, of32. reflexivity.
  - rewrite Zlength_vgen by lia. lia.
Qed.

(* store of row 2p, tile at jd; afterwards the window of the second row is cut out again *)
Lemma step_s0 : forall X W lo hi cf isf osf R p jd vl a T0 outp o0 o1,
  0 < cf -> cf <= osf -> 0 <= p -> 0 <= jd -> 0 <= vl -> jd + vl <= cf ->
  2 * p <= R - 1 -> (a = 0 -> 2 * p + 1 <= R - 1) -> (a = 0 \/ a = 1) ->
  o0 = outp + (2 * p * osf + jd) * sizeof(FLOAT) ->
  o1 = outp + (2 * p * osf + jd + (1 - a) * osf) * sizeof(FLOAT) ->
  FloatArray.full o0 vl (rv_vse_f32_list vl (vm_vec X W lo hi isf (2 * p) jd vl ++ T0)) **
  FloatArray.mixed_full outp (2 * p * osf + jd)
    (msub 0 (2 * p * osf + jd) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p jd jd)) **
  FloatArray.mixed_full (outp + (2 * p * osf + jd + vl) * sizeof(FLOAT)) ((R - 1) * osf + cf - (2 * p * osf + jd) - vl)
    (msub (2 * p * osf + jd + vl) ((R - 1) * osf + cf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p jd jd))
  |--
  FloatArray.mixed_full outp (2 * p * osf + jd + (1 - a) * osf)
    (msub 0 (2 * p * osf + jd + (1 - a) * osf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd)) **
  FloatArray.undef_full o1 vl **
  FloatArray.mixed_full (outp + (2 * p * osf + jd + (1 - a) * osf + vl) * sizeof(FLOAT))
    ((R - 1) * osf + cf - (2 * p * osf + jd + (1 - a) * osf) - vl)
    (msub (2 * p * osf + jd + (1 - a) * osf + vl) ((R - 1) * osf + cf)
       (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd)).
Proof.
  intros X W lo hi cf isf osf R p jd vl a T0 outp o0 o1 Hcf Hcfos Hp Hjd Hvl Hjv H2p Ha1 Ha H0 H1.
  assert (Hos : 0 < osf) by lia.
  assert (Hm0 : 0 <= (R - 1 - 2 * p) * osf) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hp0 : 0 <= 2 * p * osf) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hb0 : 2 * p * osf + jd + vl <= (R - 1) * osf + cf) by nia.
  assert (Hb1 : 2 * p * osf + jd + (1 - a) * osf + vl <= (R - 1) * osf + cf).
  { destruct Ha as [Ha | Ha]; subst a.
    - pose proof (Ha1 eq_refl) as H3.
      assert (0 <= (R - 1 - (2 * p + 1)) * osf) by (apply Z.mul_nonneg_nonneg; lia). nia.
    - nia. }
  assert (Hoff1 : 0 <= 2 * p * osf + jd + (1 - a) * osf).
  { destruct Ha as [Ha | Ha]; subst a; nia. }
  subst o0 o1.
  unfold msub.
  sep_apply (window_merge outp ((R - 1) * osf + cf) (2 * p * osf + jd) vl
    (sublist 0 (2 * p * osf + jd) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p jd jd))
    (rv_vse_f32_list vl (vm_vec X W lo hi isf (2 * p) jd vl ++ T0))
    (sublist (2 * p * osf + jd + vl) ((R - 1) * osf + cf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p jd jd))); [| lia | lia | lia].
  assert (Hw : sublist 0 (2 * p * osf + jd) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p jd jd) ++
               some_all (rv_vse_f32_list vl (vm_vec X W lo hi isf (2 * p) jd vl ++ T0)) ++
               sublist (2 * p * osf + jd + vl) ((R - 1) * osf + cf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p jd jd)
               = vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd).
  { unfold vm_mem2.
    apply (g_mem_write0 (vm_val X W lo hi isf) cf osf ((R - 1) * osf + cf) R p jd jd vl); try lia.
    - apply vse_vm_vec_len; lia.
    - intros u Hu. rewrite vse_vm_vec_nth by lia. reflexivity. }
  rewrite Hw.
  sep_apply (window_split outp ((R - 1) * osf + cf) (2 * p * osf + jd + (1 - a) * osf) vl
    (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd)); [| lia | lia | lia].
  entailer!.
Qed.

(* store of row 2p+(1-a) at the same tile; afterwards the whole array is one mixed array again *)
Lemma step_s1 : forall X W lo hi cf isf osf R p jd vl a T1 outp o1,
  0 < cf -> cf <= osf -> 0 <= p -> 0 <= jd -> 0 <= vl -> jd + vl <= cf ->
  2 * p <= R - 1 -> (a = 0 -> 2 * p + 1 <= R - 1) -> (a = 1 -> 2 * p = R - 1) -> (a = 0 \/ a = 1) ->
  o1 = outp + (2 * p * osf + jd + (1 - a) * osf) * sizeof(FLOAT) ->
  FloatArray.mixed_full outp (2 * p * osf + jd + (1 - a) * osf)
    (msub 0 (2 * p * osf + jd + (1 - a) * osf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd)) **
  FloatArray.full o1 vl (rv_vse_f32_list vl (vm_vec X W lo hi isf (2 * p + (1 - a)) jd vl ++ T1)) **
  FloatArray.mixed_full (outp + (2 * p * osf + jd + (1 - a) * osf + vl) * sizeof(FLOAT))
    ((R - 1) * osf + cf - (2 * p * osf + jd + (1 - a) * osf) - vl)
    (msub (2 * p * osf + jd + (1 - a) * osf + vl) ((R - 1) * osf + cf)
       (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd))
  |--
  FloatArray.mixed_full outp ((R - 1) * osf + cf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) (jd + vl)).
Proof.
  intros X W lo hi cf isf osf R p jd vl a T1 outp o1 Hcf Hcfos Hp Hjd Hvl Hjv H2p Ha1 Ha1' Ha H1.
  assert (Hos : 0 < osf) by lia.
  assert (Hp0 : 0 <= 2 * p * osf) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hoff1 : 0 <= 2 * p * osf + jd + (1 - a) * osf).
  { destruct Ha as [Ha | Ha]; subst a; nia. }
  assert (Hb1 : 2 * p * osf + jd + (1 - a) * osf + vl <= (R - 1) * osf + cf).
  { destruct Ha as [Ha | Ha]; subst a.
    - pose proof (Ha1 eq_refl) as H3.
      assert (0 <= (R - 1 - (2 * p + 1)) * osf) by (apply Z.mul_nonneg_nonneg; lia). nia.
    - assert (0 <= (R - 1 - 2 * p) * osf) by (apply Z.mul_nonneg_nonneg; lia). nia. }
  subst o1.
  unfold msub.
  sep_apply (window_merge outp ((R - 1) * osf + cf) (2 * p * osf + jd + (1 - a) * osf) vl
    (sublist 0 (2 * p * osf + jd + (1 - a) * osf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd))
    (rv_vse_f32_list vl (vm_vec X W lo hi isf (2 * p + (1 - a)) jd vl ++ T1))
    (sublist (2 * p * osf + jd + (1 - a) * osf + vl) ((R - 1) * osf + cf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd))); [| lia | lia | lia].
  assert (Hw : sublist 0 (2 * p * osf + jd + (1 - a) * osf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd) ++
               some_all (rv_vse_f32_list vl (vm_vec X W lo hi isf (2 * p + (1 - a)) jd vl ++ T1)) ++
               sublist (2 * p * osf + jd + (1 - a) * osf + vl) ((R - 1) * osf + cf) (vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) jd)
               = vm_mem2 X W lo hi cf isf osf ((R - 1) * osf + cf) p (jd + vl) (jd + vl)).
  { unfold vm_mem2.
    destruct Ha as [Ha | Ha]; subst a.
    - pose proof (Ha1 eq_refl) as H3.
      replace (2 * p * osf + jd + (1 - 0) * osf) with ((2 * p + 1) * osf + jd) by ring.
      replace (2 * p * osf + jd + (1 - 0) * osf + vl) with ((2 * p + 1) * osf + jd + vl) by ring.
      replace (2 * p + (1 - 0)) with (2 * p + 1) by ring.
      apply (g_mem_write1 (vm_val X W lo hi isf) cf osf ((R - 1) * osf + cf) R p (jd + vl) jd vl); try lia.
      + apply vse_vm_vec_len; lia.
      + intros u Hu. rewrite vse_vm_vec_nth by lia. reflexivity.
    - pose proof (Ha1' eq_refl) as H3.
      replace (2 * p * osf + jd + (1 - 1) * osf) with (2 * p * osf + jd) by ring.
      replace (2 * p * osf + jd + (1 - 1) * osf + vl) with (2 * p * osf + jd + vl) by ring.
      replace (2 * p + (1 - 1)) with (2 * p) by ring.
      apply (g_mem_write_alias (vm_val X W lo hi isf) cf osf ((R - 1) * osf + cf) R p (jd + vl) jd (jd + vl) vl); try lia.
      + apply vse_vm_vec_len; lia.
      + intros u Hu. rewrite vse_vm_vec_nth by lia. reflexivity. }
  rewrite Hw.
  entailer!.
Qed.

(* ---------------------------------------------------------------- register contents = lane list *)
Lemma vgen_ext_in : forall {A : Type} vl (f g : Z -> A), (forall j, 0 <= j < vl -> f j = g j) -> vgen vl f = vgen vl g.
Proof. intros A vl f g H. unfold vgen. apply map_ext_in. intros j Hj. apply In_Zseq0 in Hj. apply H. lia. Qed.

Lemma vle_lane : forall vl (L : list fp32) s j, 0 <= s -> 0 <= j < vl -> s + vl <= Zlength L ->
  Znth j (rv_vle_f32_list vl (sublist s (Zlength L) L)) 0 = bits_of_fp32 (Znth (s + j) L fz).
Proof.
  intros vl L s j Hs Hj Hl.
  unfold rv_vle_f32_list. rewrite Znth_vgen by lia.
  unfold bits32. rewrite Znth_sublist by lia.
  replace (j + s) with (s + j) by lia.
  rewrite (Znth_indep L (s + j) (of32 0) fz) by lia.
  reflexivity.
Qed.

Lemma app_lane : forall (L T : list Z) j, 0 <= j < Zlength L -> Znth j (L ++ T) 0 = Znth j L 0.
Proof. intros. apply app_Znth1. lia. Qed.

Lemma vm_vec_comp : forall X W lo hi isf r jd vl sx NX sw NW sb TA TB TC TD TE TF,
  NX = Zlength X -> NW = Zlength W -> 0 <= vl <= 4 -> 0 <= jd -> jd mod 4 = 0 ->
  sx = r * isf + jd -> sw = 2 * jd -> sb = 2 * jd + 4 ->
  0 <= sx -> sx + vl <= Zlength X -> sw + vl <= Zlength W -> sb + vl <= Zlength W ->
  rv_vfmin_vf_list vl
    (rv_vfmax_vf_list vl
       (rv_vfadd_vv_list vl
          (rv_vfmul_vv_list vl
             (rv_vle_f32_list vl (sublist sx NX X) ++ TA)
             (rv_vle_f32_list vl (sublist sw NW W) ++ TB) ++ TC)
          (rv_vle_f32_list vl (sublist sb NW W) ++ TD) ++ TE) (bits32 lo) ++ TF) (bits32 hi)
  = vm_vec X W lo hi isf r jd vl.
Proof.
  intros X W lo hi isf r jd vl sx NX sw NW sb TA TB TC TD TE TF HNX HNW Hvl Hjd Hj4 Hsx Hsw Hsb Hsx0 Hx Hw Hb.
  subst NX NW.
  unfold rv_vfmin_vf_list, vmap1, vm_vec. apply vgen_ext_in. intros j Hj.
  assert (Hl : forall (g : Z -> Z -> Z) A B, Zlength (vmap2 g vl A B) = vl) by (intros; unfold vmap2; apply Zlength_vgen; lia).
  assert (Hl1 : forall (f : Z -> Z) A, Zlength (vmap1 f vl A) = vl) by (intros; unfold vmap1; apply Zlength_vgen; lia).
  assert (HlE : Zlength (rv_vfmax_vf_list vl (rv_vfadd_vv_list vl (rv_vfmul_vv_list vl (rv_vle_f32_list vl (sublist sx (Zlength X) X) ++ TA)
                 (rv_vle_f32_list vl (sublist sw (Zlength W) W) ++ TB) ++ TC) (rv_vle_f32_list vl (sublist sb (Zlength W) W) ++ TD) ++ TE) (bits32 lo)) = vl)
    by (unfold rv_vfmax_vf_list; apply Hl1).
  rewrite app_lane by lia.
  unfold rv_vfmax_vf_list, vmap1. rewrite Znth_vgen by lia.
  assert (Hadd : Zlength (rv_vfadd_vv_list vl (rv_vfmul_vv_list vl (rv_vle_f32_list vl (sublist sx (Zlength X) X) ++ TA)
                 (rv_vle_f32_list vl (sublist sw (Zlength W) W) ++ TB) ++ TC) (rv_vle_f32_list vl (sublist sb (Zlength W) W) ++ TD)) = vl)
    by (unfold rv_vfadd_vv_list; apply Hl).
  rewrite app_lane by lia.
  unfold rv_vfadd_vv_list, vmap2. rewrite Znth_vgen by lia.
  assert (Hmul : Zlength (rv_vfmul_vv_list vl (rv_vle_f32_list vl (sublist sx (Zlength X) X) ++ TA)
                 (rv_vle_f32_list vl (sublist sw (Zlength W) W) ++ TB)) = vl)
    by (unfold rv_vfmul_vv_list; apply Hl).
  rewrite app_lane by lia.
  unfold rv_vfmul_vv_list, vmap2. rewrite Znth_vgen by lia.
  assert (HlA : Zlength (rv_vle_f32_list vl (sublist sx (Zlength X) X)) = vl) by (apply Zlength_vle_f32; lia).
  assert (HlB : Zlength (rv_vle_f32_list vl (sublist sw (Zlength W) W)) = vl) by (apply Zlength_vle_f32; lia).
  assert (HlC : Zlength (rv_vle_f32_list vl (sublist sb (Zlength W) W)) = vl) by (apply Zlength_vle_f32; lia).
  rewrite (app_lane (rv_vle_f32_list vl (sublist sx (Zlength X) X)) TA j) by lia.
  rewrite (app_lane (rv_vle_f32_list vl (sublist sw (Zlength W) W)) TB j) by lia.
  rewrite (app_lane (rv_vle_f32_list vl (sublist sb (Zlength W) W)) TD j) by lia.
  rewrite (vle_lane vl X sx j) by lia.
  rewrite (vle_lane vl W sw j) by lia.
  rewrite (vle_lane vl W sb j) by lia.
  unfold vm_lane_bits, ref_lane, bits32.
  assert (E1 : sx + j = r * isf + (jd + j)) by lia.
  assert (E2 : sw + j = 8 * ((jd + j) / 4) + (jd + j) mod 4).
  { clear - Hj Hvl Hj4 Hjd Hsw. subst sw. Z.div_mod_to_equations. lia. }
  assert (E3 : sb + j = 8 * ((jd + j) / 4) + 4 + (jd + j) mod 4).
  { clear - Hj Hvl Hj4 Hjd Hsb. subst sb. Z.div_mod_to_equations. lia. }
  rewrite E1, E2, E3. reflexivity.
Qed.

Lemma alias_facts : forall R rows p a, a = vm_alias rows -> R - rows = 2 * p -> 2 * p < R ->
  (a = 0 \/ a = 1) /\ (a = 0 -> 2 * p + 1 <= R - 1) /\ (a = 1 -> 2 * p = R - 1).
Proof.
  intros R rows p a Ha H1 H2. unfold vm_alias in Ha.
  destruct (rows <? 2) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
Qed.

Ltac valf :=
  match goal with
  | H1 : ?a = vm_alias ?r, H2 : (?R - ?r = 2 * ?p)%Z, H3 : (2 * ?p < ?R)%Z |- _ =>
      let F := fresh "AF" in pose proof (alias_facts R r p a H1 H2 H3) as F; destruct F as [?Hao [?Ha0 ?Ha1]]
  end.
