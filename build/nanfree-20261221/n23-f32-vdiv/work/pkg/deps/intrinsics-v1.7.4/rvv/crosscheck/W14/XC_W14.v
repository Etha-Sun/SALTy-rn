(* Cross-check W14 (f32-rmax, RVV side) <-> unified library lib/rvv/RvvModel.v.
   Package (verbatim copies under pkg/, logical names RmaxF32 / RvvLib): RmaxF32.LaneBase (bits32, of32), RmaxF32.Core (isnanb, key, kmax, vgen),
   RvvLib.RvvLanes (canon_nan, rvv_fmax, vle32_list, vfmax_tu_list, vredmax_val, vsetvl_rel, vsl_ok, vsl_app).
   Representation: both sides use float32 bit patterns (Z in [0,2^32)), unsigned UIntArray lanes: no conversion needed.
   Status per function (see XC_W14.md): vsetvl_rel / vsl_ok / vsl_app / bits32 / canon_nan / vle32_list / vfmax_tu_list / vredmax_val:
   proved (the last two relative to the pointwise agreement of rvv_fmax and rv_fmax, which is
   (a) PROVED when an operand is a NaN, (b) only CHECKED by vm_compute on a pool of 1091 x 1091 bit-pattern pairs when both are numbers:
   the proof that the key order of W14 (kmax) is Flocq's Bcompare order was not completed; xc/FloatOrder.v is an unfinished attempt and is not used). *)
From Coq Require Import ZArith Bool Lia List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
Require RmaxF32.LaneBase RmaxF32.Core RvvLib.RvvLanes.
From VektoRvv Require Import RvvModel RvvNan.
From XcA Require Import XcList pool.
Import ListNotations.
Local Open Scope Z_scope.

Module WL := RvvLib.RvvLanes.
Module WC := RmaxF32.Core.
Module WB := RmaxF32.LaneBase.

(* ------------------------------------------------------------------ definitions that coincide *)
Lemma xc_W14_vsetvl_rel : forall N avl vl, WL.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.
Proof. intros. split; intro H; exact H. Qed.
Lemma xc_W14_vsl_ok : forall N vf, WL.vsl_ok N vf <-> vsl_ok N vf.
Proof. intros. split; intro H; exact H. Qed.
Lemma xc_W14_vsl_app : forall vf a, WL.vsl_app vf a = vsl_app vf a.
Proof. reflexivity. Qed.
Lemma xc_W14_bits32 : forall x, WB.bits32 x = bits32 x.
Proof. reflexivity. Qed.
Lemma xc_W14_of32 : forall z, WB.of32 z = of32 z.
Proof. reflexivity. Qed.
Lemma xc_W14_canon_nan : WL.canon_nan = cnan_bits.
Proof. reflexivity. Qed.
Lemma xc_W14_isnanb : forall z, WC.isnanb z = isnan32 z.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ rvv_fmax: NaN branches proved, numeric branch checked *)
Lemma xc_W14_rvv_fmax_nan : forall a b, isnan32 a = true \/ isnan32 b = true -> WL.rvv_fmax a b = rv_fmax a b.
Proof.
  intros a b [H|H]; unfold WL.rvv_fmax, rv_fmax, WC.isnanb; rewrite ?xc_W14_canon_nan; unfold isnan32 in *.
  - rewrite H. reflexivity.
  - rewrite H. destruct (2139095040 <? a mod 2147483648); reflexivity.
Qed.

Definition xc_W14_fmax_agree_b : bool :=
  forallb (fun a => forallb (fun b => Z.eqb (WL.rvv_fmax a b) (rv_fmax a b)) xc_pool) xc_pool.
Example xc_W14_rvv_fmax_pool_checked : xc_W14_fmax_agree_b = true.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ list functions, structural *)
Lemma xc_W14_vgen : forall {A : Type} (n : Z) (f : Z -> A), 0 <= n -> WC.vgen n f = vgen n f.
Proof.
  intros A n f Hn. unfold WC.vgen, vgen. rewrite map_of_nat_seq. simpl. reflexivity.
Qed.

(* vfmax_tu_list = library vtu2 rv_fmax when the lane function agrees (pointwise, on the lanes < vl) *)
Lemma xc_W14_vfmax_tu_list : forall vl M Y,
  (forall j, 0 <= j < Zlength M -> j < vl -> WL.rvv_fmax (Znth j M 0) (Znth j Y 0) = rv_fmax (Znth j M 0) (Znth j Y 0)) ->
  WL.vfmax_tu_list vl M Y = rv_vfmax_vv_tu_list vl M Y.
Proof.
  intros vl M Y H. unfold WL.vfmax_tu_list, rv_vfmax_vv_tu_list, vtu2. rewrite xc_W14_vgen by apply Zlength_nonneg.
  apply vgen_ext. intros j Hj. destruct (j <? vl) eqn:E; [|reflexivity].
  apply Z.ltb_lt in E. apply H; lia.
Qed.

Lemma xc_W14_sublist_all : forall {A : Type} (l : list A), sublist 0 (Zlength l) l = l.
Proof.
  intros A l. unfold sublist. rewrite Z2Nat.inj_0. simpl. rewrite Zlength_correct, Nat2Z.id. apply firstn_all.
Qed.

Lemma xc_W14_vle32_list : forall vl L n, 0 <= vl -> vl <= Zlength L -> n = Zlength L ->
  WL.vle32_list vl L = rv_vle_f32_list vl (sublist 0 n L).
Proof.
  intros vl L n Hvl Hl Hn. subst n. rewrite xc_W14_sublist_all. unfold WL.vle32_list, rv_vle_f32_list.
  rewrite xc_W14_vgen by exact Hvl.
  apply vgen_ext. intros j Hj. unfold WB.bits32, bits32. f_equal.
Qed.

Lemma xc_W14_rv_fmax_range : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= rv_fmax a b < 4294967296.
Proof.
  intros a b Ha Hb. unfold rv_fmax. destruct (isnan32 a); [destruct (isnan32 b); [unfold cnan_bits; lia|lia]|].
  destruct (isnan32 b); [lia|]. destruct (Binary.Bcompare 24 128 (of32 a) (of32 b)) as [[| |]|]; try lia.
  all: destruct (sign32 a); lia.
Qed.

Lemma xc_W14_vredmax_val : forall vl V init,
  (forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> WL.rvv_fmax a b = rv_fmax a b) ->
  0 <= init < 4294967296 -> Forall (fun z => 0 <= z < 4294967296) (sublist 0 vl V) ->
  WL.vredmax_val vl V init = rv_vfredmax_val vl V init.
Proof.
  intros vl V init H Hi Hl. unfold WL.vredmax_val, rv_vfredmax_val. remember (sublist 0 vl V) as l. clear Heql.
  revert init Hi Hl. induction l as [|x l IH]; intros init Hi Hl; simpl; [reflexivity|].
  inversion Hl; subst. rewrite H by assumption. apply IH; [apply xc_W14_rv_fmax_range; assumption | assumption].
Qed.
