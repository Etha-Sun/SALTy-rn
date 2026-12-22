(* Cross-check W17 (s8/u8 rmin/rmax/rminmax family, RVV side) <-> unified RVV library (lib/rvv/RvvModel.v).
   W17 keeps int8 lanes as SIGNED values and uint8 lanes as values in [0,255]; the library keeps unsigned cells (bit patterns).
   Correspondence: signed families: library cell = u8 (W17 lane); unsigned families: library cell = W17 lane.
   The same W17 functions vmax_tu_list / vmin_tu_list / rmax_fold / rmin_fold serve both the signed and the unsigned intrinsics
   (vmax/vmaxu, vmin/vminu, vredmax/vredmaxu, vredmin/vredminu); one lemma per use. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel.
From XcA Require Import XcList.
Require VekLib.Vspec.
Require VekLib.RvvLanes.
Import ListNotations.
Local Open Scope Z_scope.

Definition in8 (z : Z) : Prop := -128 <= z <= 127.
Definition inu8 (z : Z) : Prop := 0 <= z <= 255.

Lemma s8_u8 : forall z, in8 z -> s8 (u8 z) = z.
Proof.
  intros z [H1 H2]. unfold s8, u8. rewrite Z.mod_mod by lia.
  destruct (Z_lt_ge_dec z 0).
  - assert (E : z mod 256 = z + 256) by (rewrite <- (Z.mod_add z 1 256) by lia; rewrite Z.mod_small by lia; lia).
    rewrite E. cbv zeta. destruct (Z.ltb_spec (z + 256) 128); lia.
  - rewrite Z.mod_small by lia. cbv zeta. destruct (Z.ltb_spec z 128); lia.
Qed.
Lemma u8_inu8 : forall z, inu8 z -> u8 z = z.
Proof. intros z [H1 H2]. unfold u8. apply Z.mod_small. lia. Qed.
Lemma u8_0 : u8 0 = 0. Proof. reflexivity. Qed.
Lemma id_0 : (fun z : Z => z) 0 = 0. Proof. reflexivity. Qed.

Lemma max_s8_cells : forall x y, in8 x -> in8 y -> rv_max_s8 (u8 x) (u8 y) = u8 (Z.max x y).
Proof.
  intros x y Hx Hy. unfold rv_max_s8. rewrite (s8_u8 x Hx), (s8_u8 y Hy).
  destruct (Z.ltb_spec x y).
  - rewrite Z.max_r by lia. reflexivity.
  - rewrite Z.max_l by lia. reflexivity.
Qed.
Lemma min_s8_cells : forall x y, in8 x -> in8 y -> rv_min_s8 (u8 x) (u8 y) = u8 (Z.min x y).
Proof.
  intros x y Hx Hy. unfold rv_min_s8. rewrite (s8_u8 x Hx), (s8_u8 y Hy).
  destruct (Z.ltb_spec y x).
  - rewrite Z.min_r by lia. reflexivity.
  - rewrite Z.min_l by lia. reflexivity.
Qed.
Lemma max_u8_eq : forall x y, rv_max_u8 x y = Z.max x y.
Proof. intros. unfold rv_max_u8. destruct (Z.ltb_spec x y); [rewrite Z.max_r | rewrite Z.max_l]; lia. Qed.
Lemma min_u8_eq : forall x y, rv_min_u8 x y = Z.min x y.
Proof. intros. unfold rv_min_u8. destruct (Z.ltb_spec y x); [rewrite Z.min_r | rewrite Z.min_l]; lia. Qed.

Lemma Forall_true_Z : forall l : list Z, Forall (fun _ : Z => True) l.
Proof. induction l; constructor; auto. Qed.

(* ---- vsetvl_rel ---- *)
Lemma xc_W17_vsetvl_rel : forall N avl vl, VekLib.RvvLanes.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.
Proof. intros. unfold VekLib.RvvLanes.vsetvl_rel, vsetvl_rel. tauto. Qed.

(* ---- tail-undisturbed max/min ---- *)
Lemma pmax_is_ptu : forall vl M Y, VekLib.RvvLanes.vmax_tu_list vl M Y = ptu Z.max vl M Y.
Proof. intros vl M. revert vl. induction M as [|m M IH]; intros vl Y; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma pmin_is_ptu : forall vl M Y, VekLib.RvvLanes.vmin_tu_list vl M Y = ptu Z.min vl M Y.
Proof. intros vl M. revert vl. induction M as [|m M IH]; intros vl Y; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

(* qcp_p_vmax_vv_i8m8_tu *)
Lemma xc_W17_vmax_tu_list_s8 : forall vl M Y, Forall in8 M -> Forall in8 Y ->
  rv_vmax_s8_tu_list vl (map u8 M) (map u8 Y) = map u8 (VekLib.RvvLanes.vmax_tu_list vl M Y).
Proof.
  intros. rewrite pmax_is_ptu. unfold rv_vmax_s8_tu_list.
  apply (tu_cells Z.max rv_max_s8 u8 in8 u8_0 ltac:(unfold in8; lia) (fun x y Hx Hy => max_s8_cells x y Hx Hy)); assumption.
Qed.
(* qcp_p_vmin_vv_i8m8_tu *)
Lemma xc_W17_vmin_tu_list_s8 : forall vl M Y, Forall in8 M -> Forall in8 Y ->
  rv_vmin_s8_tu_list vl (map u8 M) (map u8 Y) = map u8 (VekLib.RvvLanes.vmin_tu_list vl M Y).
Proof.
  intros. rewrite pmin_is_ptu. unfold rv_vmin_s8_tu_list.
  apply (tu_cells Z.min rv_min_s8 u8 in8 u8_0 ltac:(unfold in8; lia) (fun x y Hx Hy => min_s8_cells x y Hx Hy)); assumption.
Qed.
(* qcp_p_vmaxu_vv_u8m8_tu / qcp_p_vminu_vv_u8m8_tu: cells = lanes, no range hypothesis needed *)
Lemma xc_W17_vmax_tu_list_u8 : forall vl M Y, rv_vmax_u8_tu_list vl M Y = VekLib.RvvLanes.vmax_tu_list vl M Y.
Proof.
  intros. rewrite pmax_is_ptu. unfold rv_vmax_u8_tu_list.
  pose proof (tu_cells Z.max rv_max_u8 (fun z => z) (fun _ => True) id_0 I
    (fun x y _ _ => max_u8_eq x y) vl M Y (Forall_true_Z M) (Forall_true_Z Y)) as H.
  rewrite !map_id in H. exact H.
Qed.
Lemma xc_W17_vmin_tu_list_u8 : forall vl M Y, rv_vmin_u8_tu_list vl M Y = VekLib.RvvLanes.vmin_tu_list vl M Y.
Proof.
  intros. rewrite pmin_is_ptu. unfold rv_vmin_u8_tu_list.
  pose proof (tu_cells Z.min rv_min_u8 (fun z => z) (fun _ => True) id_0 I
    (fun x y _ _ => min_u8_eq x y) vl M Y (Forall_true_Z M) (Forall_true_Z Y)) as H.
  rewrite !map_id in H. exact H.
Qed.

(* ---- reductions: element 0 of the destination of vredmax/vredmin(u) ---- *)
Lemma rmax_fold_is_fold : forall l acc, VekLib.Vspec.rmax_fold acc l = fold_left Z.max l acc.
Proof. induction l as [|x l IH]; intros; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma rmin_fold_is_fold : forall l acc, VekLib.Vspec.rmin_fold acc l = fold_left Z.min l acc.
Proof. induction l as [|x l IH]; intros; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

(* qcp_p_vredmax *)
Lemma xc_W17_rmax_fold_s8 : forall vl V init, in8 init -> Forall in8 V ->
  rv_vredmax_s8_val vl (map u8 V) (u8 init) = u8 (VekLib.Vspec.rmax_fold init (sublist 0 vl V)).
Proof.
  intros vl V init Hi HV. unfold rv_vredmax_s8_val. rewrite sublist_map_c, rmax_fold_is_fold.
  apply (fold_cells Z.max rv_max_s8 u8 in8).
  - intros x y Hx Hy. unfold in8 in *; lia.
  - intros. apply max_s8_cells; auto.
  - exact Hi.
  - apply Forall_sublist. exact HV.
Qed.
(* qcp_p_vredmin *)
Lemma xc_W17_rmin_fold_s8 : forall vl V init, in8 init -> Forall in8 V ->
  rv_vredmin_s8_val vl (map u8 V) (u8 init) = u8 (VekLib.Vspec.rmin_fold init (sublist 0 vl V)).
Proof.
  intros vl V init Hi HV. unfold rv_vredmin_s8_val. rewrite sublist_map_c, rmin_fold_is_fold.
  apply (fold_cells Z.min rv_min_s8 u8 in8).
  - intros x y Hx Hy. unfold in8 in *; lia.
  - intros. apply min_s8_cells; auto.
  - exact Hi.
  - apply Forall_sublist. exact HV.
Qed.
(* qcp_p_vredmaxu / qcp_p_vredminu: cells = lanes *)
Lemma xc_W17_rmax_fold_u8 : forall vl V init,
  rv_vredmax_u8_val vl V init = VekLib.Vspec.rmax_fold init (sublist 0 vl V).
Proof.
  intros vl V init. unfold rv_vredmax_u8_val. rewrite rmax_fold_is_fold.
  remember (sublist 0 vl V) as l. clear Heql. revert init. induction l as [|x l IH]; intros i0; simpl; [reflexivity|].
  rewrite max_u8_eq. apply IH.
Qed.
Lemma xc_W17_rmin_fold_u8 : forall vl V init,
  rv_vredmin_u8_val vl V init = VekLib.Vspec.rmin_fold init (sublist 0 vl V).
Proof.
  intros vl V init. unfold rv_vredmin_u8_val. rewrite rmin_fold_is_fold.
  remember (sublist 0 vl V) as l. clear Heql. revert init. induction l as [|x l IH]; intros i0; simpl; [reflexivity|].
  rewrite min_u8_eq. apply IH.
Qed.

(* ---- structural contracts (no named function) ---- *)
(* vle8_v_i8m8: W17 cell j = L[j] (j < vl), CharArray memory (signed); library: rv_vle_s8_list on the same memory, cells u8 *)
Lemma xc_W17_vle8_i8m8 : forall vl L, 0 <= vl <= Zlength L -> rv_vle_s8_list vl L = map u8 (sublist 0 vl L).
Proof.
  intros vl L Hv. apply list_ext_Znth.
  - unfold rv_vle_s8_list. rewrite Zlength_vgen by lia. rewrite Zlength_map', Zlength_sublist_in by lia. lia.
  - intros i Hi. unfold rv_vle_s8_list in *. rewrite Zlength_vgen in Hi by lia.
    rewrite Znth_vgen by lia. rewrite (Znth_map_c u8 _ _ u8_0), Znth_sublist_ge by lia. f_equal. f_equal. lia.
Qed.
(* vle8_v_u8m8: UCharArray memory, cell = element *)
Lemma xc_W17_vle8_u8m8 : forall vl L, 0 <= vl <= Zlength L -> rv_vle_u8_list vl L = sublist 0 vl L.
Proof.
  intros vl L Hv. apply list_ext_Znth.
  - unfold rv_vle_u8_list. rewrite Zlength_vgen by lia. rewrite Zlength_sublist_in by lia. lia.
  - intros i Hi. unfold rv_vle_u8_list in *. rewrite Zlength_vgen in Hi by lia.
    rewrite Znth_vgen by lia. rewrite Znth_sublist_ge by lia. f_equal. lia.
Qed.
(* the library's general base+index form read at index k equals W17's prefix read of the sub-array *)
Lemma xc_W17_vle8_idx_u8 : forall k vl L, 0 <= k -> 0 <= vl -> k + vl <= Zlength L ->
  rv_vle_u8_list vl (sublist k (Zlength L) L) = sublist k (k + vl) L.
Proof.
  intros k vl L Hk Hv Hl. rewrite xc_W17_vle8_u8m8.
  - apply sublist_sublist0; auto.
  - split; [lia|]. rewrite Zlength_sublist_in; lia.
Qed.
(* vle8_v_i8m1 / vle8_v_u8m1 with vl == 1 (store(p, char, x) / store(p, unsigned char, x)) *)
Lemma xc_W17_vle8_i8m1 : forall x, rv_vle_s8_list 1 [x] = [u8 x].
Proof. intros. reflexivity. Qed.
Lemma xc_W17_vle8_u8m1 : forall x, inu8 x -> rv_vle_u8_list 1 [x] = [x].
Proof. intros. reflexivity. Qed.
(* vmv_x_s *)
Lemma xc_W17_vmv_x_s_i8 : forall B, Forall in8 B -> rv_vmv_x_s_s8 (map u8 B) = Znth 0 B 0.
Proof.
  intros B HB. unfold rv_vmv_x_s_s8. rewrite (Znth_map_c u8 B 0 u8_0).
  apply s8_u8. apply (Forall_Znth_P in8); [unfold in8; lia | exact HB].
Qed.
Lemma xc_W17_vmv_x_s_u8 : forall B, Forall inu8 B -> rv_vmv_x_s_u8 B = Znth 0 B 0.
Proof.
  intros B HB. unfold rv_vmv_x_s_u8. apply u8_inu8.
  apply (Forall_Znth_P inu8); [unfold inu8; lia | exact HB].
Qed.
