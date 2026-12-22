(* Cross-check W04 (s8-rmax, RVV side) <-> unified RVV library (lib/rvv/RvvModel.v).
   W04 keeps int8 lanes as SIGNED values (CharArray, in8); the library keeps register cells as unsigned bit patterns.
   Correspondence used throughout: library cell = u8 (W04 lane).  Memory (CharArray) stays signed on both sides. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel.
From XcA Require Import XcList.
Require RmaxSpec.RmaxSpec.
Require RmaxRvv.Lanes.
Import ListNotations.
Local Open Scope Z_scope.

Definition in8 (z : Z) : Prop := -128 <= z <= 127.

Lemma s8_u8 : forall z, in8 z -> s8 (u8 z) = z.
Proof.
  intros z [H1 H2]. unfold s8, u8. rewrite Z.mod_mod by lia.
  destruct (Z_lt_ge_dec z 0).
  - assert (E : z mod 256 = z + 256) by (rewrite <- (Z.mod_add z 1 256) by lia; rewrite Z.mod_small by lia; lia).
    rewrite E. cbv zeta. destruct (Z.ltb_spec (z + 256) 128); lia.
  - rewrite Z.mod_small by lia. cbv zeta. destruct (Z.ltb_spec z 128); lia.
Qed.

Lemma u8_0 : u8 0 = 0. Proof. reflexivity. Qed.

Lemma max_s8_cells : forall x y, in8 x -> in8 y -> rv_max_s8 (u8 x) (u8 y) = u8 (Z.max x y).
Proof.
  intros x y Hx Hy. unfold rv_max_s8. rewrite (s8_u8 x Hx), (s8_u8 y Hy).
  destruct (Z.ltb_spec x y).
  - rewrite Z.max_r by lia. reflexivity.
  - rewrite Z.max_l by lia. reflexivity.
Qed.

(* ---- vsetvl_rel: identical relation ---- *)
Lemma xc_W04_vsetvl_rel : forall N avl vl, RmaxRvv.Lanes.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.
Proof. intros. unfold RmaxRvv.Lanes.vsetvl_rel, vsetvl_rel. tauto. Qed.

(* W04 states the relation; the library's canonical form is deterministic (vsl_ok); the relation is its corollary *)
Lemma xc_W04_vsetvl_rel_from_vsl : forall N vf a, vsl_ok N vf -> 0 < a -> RmaxRvv.Lanes.vsetvl_rel N a (vsl_app vf a).
Proof. intros. apply xc_W04_vsetvl_rel. apply vsetvl_rel_of_vsl; auto. Qed.

(* ---- vmax_tu_list (qcp_p_vmax_vv_i8m8_tu): tail undisturbed signed max ---- *)
Lemma ptu_is_pkg : forall vl M Y, RmaxRvv.Lanes.vmax_tu_list vl M Y = ptu Z.max vl M Y.
Proof.
  intros vl M. revert vl. induction M as [|m M IH]; intros vl Y; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma xc_W04_vmax_tu_list : forall vl M Y, Forall in8 M -> Forall in8 Y ->
  rv_vmax_s8_tu_list vl (map u8 M) (map u8 Y) = map u8 (RmaxRvv.Lanes.vmax_tu_list vl M Y).
Proof.
  intros. rewrite ptu_is_pkg. unfold rv_vmax_s8_tu_list.
  apply (tu_cells Z.max rv_max_s8 u8 in8 u8_0 ltac:(unfold in8; lia) (fun x y Hx Hy => max_s8_cells x y Hx Hy)); assumption.
Qed.

(* ---- rmax_fold (qcp_p_vredmax): element 0 of the destination ---- *)
Lemma rmax_fold_is_fold : forall l acc, RmaxSpec.RmaxSpec.rmax_fold acc l = fold_left Z.max l acc.
Proof. induction l as [|x l IH]; intros; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma xc_W04_rmax_fold : forall vl V init, in8 init -> Forall in8 V ->
  rv_vredmax_s8_val vl (map u8 V) (u8 init) = u8 (RmaxSpec.RmaxSpec.rmax_fold init (sublist 0 vl V)).
Proof.
  intros vl V init Hi HV. unfold rv_vredmax_s8_val. rewrite sublist_map_c, rmax_fold_is_fold.
  apply (fold_cells Z.max rv_max_s8 u8 in8).
  - intros x y Hx Hy. unfold in8 in *; lia.
  - intros. apply max_s8_cells; auto.
  - exact Hi.
  - apply Forall_sublist. exact HV.
Qed.

(* ---- structural contracts (no named function): vle8_v_i8m8 / vle8_v_i8m1 (vl = 1) / vmv_x_s ---- *)
(* W04: register cell j = L[j] (j < vl) for a CharArray memory L; library: rv_vle_s8_list vl L, cells u8.  The library's general
   base+index form reads sublist idx n L; W04's contract is the case idx = 0 (p == base). *)
Lemma xc_W04_vle8_i8m8 : forall vl L, 0 <= vl <= Zlength L ->
  rv_vle_s8_list vl L = map u8 (sublist 0 vl L).
Proof.
  intros vl L Hv. apply list_ext_Znth.
  - unfold rv_vle_s8_list. rewrite Zlength_vgen by lia. rewrite Zlength_map', Zlength_sublist_in by lia. lia.
  - intros i Hi. unfold rv_vle_s8_list in *. rewrite Zlength_vgen in Hi by lia.
    rewrite Znth_vgen by lia. rewrite (Znth_map_c u8 _ _ u8_0), Znth_sublist_ge by lia. f_equal. f_equal. lia.
Qed.

(* the library's general form for an interior start index k: the same list as the sublist k.. read at index 0 *)
Lemma xc_W04_vle8_i8m8_idx : forall k vl L, 0 <= k -> 0 <= vl -> k + vl <= Zlength L ->
  rv_vle_s8_list vl (sublist k (Zlength L) L) = map u8 (sublist k (k + vl) L).
Proof.
  intros k vl L Hk Hv Hl.
  rewrite xc_W04_vle8_i8m8.
  - rewrite sublist_sublist0 by lia. reflexivity.
  - split; [lia|]. rewrite Zlength_sublist_in; lia.
Qed.

(* vle8_v_i8m1 with vl == 1 (store(p, char, x)): cell 0 = u8 x *)
Lemma xc_W04_vle8_i8m1 : forall x, rv_vle_s8_list 1 [x] = [u8 x].
Proof. intros. reflexivity. Qed.

(* vmv_x_s_i8m1_i8: __return == Znth(0, B, 0) with B signed; library: rv_vmv_x_s_s8 on cells *)
Lemma xc_W04_vmv_x_s_i8 : forall B, Forall in8 B -> rv_vmv_x_s_s8 (map u8 B) = Znth 0 B 0.
Proof.
  intros B HB. unfold rv_vmv_x_s_s8. rewrite (Znth_map_c u8 B 0 u8_0).
  apply s8_u8. apply (Forall_Znth_P in8); [unfold in8; lia | exact HB].
Qed.
