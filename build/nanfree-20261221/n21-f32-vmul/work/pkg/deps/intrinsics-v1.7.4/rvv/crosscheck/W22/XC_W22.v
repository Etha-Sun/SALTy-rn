(* Cross-check W22 (f32-qs8-vcvt, RVV side) <-> unified library lib/rvv/RvvModel.v.
   Package functions (verbatim copies under pkg/, logical name CvtLanes): RvvLanes.v, RvvLists.v, CvtOps.v, LaneBase.v, Vsetvl.v.
   Correspondence: package lanes are bit patterns (Z): float lanes in [0,2^32); i32 lanes in [0,2^32); i16 in a 32-bit container
   (value < 2^16); i8 in a 32-bit container (value < 2^8).  The library cells are u32/u16/u8 with the same numerical values,
   so lists correspond element for element (no conversion).  Scalar float operands: package fp32 s <-> library bits32 s. *)
From Coq Require Import ZArith Bool Lia List.
From AUXLib Require Import ListLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary.
From SimpleC.SL Require Import FloatLib.
Require CvtLanes.LaneBase CvtLanes.CvtOps CvtLanes.RvvLanes CvtLanes.RvvLists CvtLanes.Vsetvl.
From VektoRvv Require Import RvvModel RvvNan.
Require Import XCB_Common.
Import ListNotations.
Local Open Scope Z_scope.

Module PL := CvtLanes.RvvLanes.
Module PS := CvtLanes.RvvLists.

(* the package's bits32/of32/M32 are the library's (same definitions) *)
Lemma xc_W22_of32 : CvtLanes.LaneBase.of32 = of32. Proof. reflexivity. Qed.
Lemma xc_W22_bits32 : CvtLanes.LaneBase.bits32 = bits32. Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ generic list-level transfer *)
Lemma xc_W22_vmap1_ext : forall f g vl X,
  (forall j, 0 <= j < vl -> f (Znth j X 0) = g (Znth j X 0)) -> PS.vmap1 f vl X = vmap1 g vl X.
Proof.
  intros f g vl X H. unfold PS.vmap1, PS.vgen, vmap1, vgen.
  apply map_ext_in. intros j Hj. apply xc_in_vgen_idx in Hj. apply H. lia.
Qed.

(* ------------------------------------------------------------------ vadd_vx *)
Lemma xc_W22_vadd_vx_list : forall vl X s, PS.vadd_vx_list vl X s = rv_vadd_vx_i32_list vl X s.
Proof. intros. reflexivity. Qed.

(* ------------------------------------------------------------------ vfcvt.x.f.v *)
Lemma xc_W22_vfcvt_x_f_elem : forall a, PL.rvv_vfcvt_x_f (of32 a) = rv_fcvt_x_f a.
Proof.
  intros a. unfold PL.rvv_vfcvt_x_f, PL.isnan, rv_fcvt_x_f.
  generalize (of32 a) as x. intros x.
  destruct x as [s|s|s pl H|s m e H]; try reflexivity.
  unfold u32, clampZ, CvtLanes.LaneBase.M32, CvtLanes.CvtOps.f2z_rne, f2z_rne, CvtLanes.CvtOps.rne_zdiv, rne_zdiv.
  simpl. rewrite (Z.min_comm 2147483647). reflexivity.
Qed.
Lemma xc_W22_vfcvt_x_f_list : forall vl X, PS.vfcvt_x_f_list vl X = rv_vfcvt_x_f_list vl X.
Proof.
  intros. unfold PS.vfcvt_x_f_list, rv_vfcvt_x_f_list. apply xc_W22_vmap1_ext. intros j Hj.
  apply xc_W22_vfcvt_x_f_elem.
Qed.

(* ------------------------------------------------------------------ vfmax.vf / vfmin.vf (bit-exact, also for NaN) *)
Lemma xc_W22_fmax_elem : forall a s, 0 <= a < 4294967296 ->
  bits32 (PL.rvv_vfmax_vf (of32 a) s) = rv_fmax a (bits32 s).
Proof.
  intros a s Ha.
  pose proof (xc_isnan32_bits s) as Hs. pose proof (xc_isnan32_iff a Ha) as Ha'.
  pose proof (bits32_of32 a Ha) as Hb. pose proof (xc_sign32_testbit a Ha) as Hsg.
  unfold PL.rvv_vfmax_vf, PL.isnan, PL.cnan, PL.signbit, rv_fmax. rewrite xc_W22_bits32, xc_W22_of32.
  rewrite <- Ha', Hs, of32_bits32. rewrite Hb, <- Hsg.
  unfold fp32_compare.
  destruct (isnan32 a) eqn:Ea; destruct (Binary.is_nan 24 128 s) eqn:Es.
  - rewrite bits32_of32 by lia. reflexivity.
  - reflexivity.
  - exact Hb.
  - destruct (Binary.Bcompare 24 128 (of32 a) s) as [[| |]|]; try reflexivity; try exact Hb;
      destruct (sign32 a); try reflexivity; exact Hb.
Qed.

Lemma xc_W22_fmin_elem : forall a s, 0 <= a < 4294967296 ->
  bits32 (PL.rvv_vfmin_vf (of32 a) s) = rv_fmin a (bits32 s).
Proof.
  intros a s Ha.
  pose proof (xc_isnan32_bits s) as Hs. pose proof (xc_isnan32_iff a Ha) as Ha'.
  pose proof (bits32_of32 a Ha) as Hb. pose proof (xc_sign32_testbit a Ha) as Hsg.
  unfold PL.rvv_vfmin_vf, PL.isnan, PL.cnan, PL.signbit, rv_fmin. rewrite xc_W22_bits32, xc_W22_of32.
  rewrite <- Ha', Hs, of32_bits32. rewrite Hb, <- Hsg.
  unfold fp32_compare.
  destruct (isnan32 a) eqn:Ea; destruct (Binary.is_nan 24 128 s) eqn:Es.
  - rewrite bits32_of32 by lia. reflexivity.
  - reflexivity.
  - exact Hb.
  - destruct (Binary.Bcompare 24 128 (of32 a) s) as [[| |]|]; try reflexivity; try exact Hb;
      destruct (sign32 a); try reflexivity; exact Hb.
Qed.

Definition in_range_lanes (vl : Z) (X : list Z) : Prop := forall j, 0 <= j < vl -> 0 <= Znth j X 0 < 4294967296.

Lemma xc_W22_vfmax_vf_list : forall vl X s, in_range_lanes vl X ->
  PS.vfmax_vf_list vl X s = rv_vfmax_vf_list vl X (bits32 s).
Proof.
  intros vl X s H. unfold PS.vfmax_vf_list, rv_vfmax_vf_list. apply xc_W22_vmap1_ext. intros j Hj.
  apply xc_W22_fmax_elem. apply H. exact Hj.
Qed.
Lemma xc_W22_vfmin_vf_list : forall vl X s, in_range_lanes vl X ->
  PS.vfmin_vf_list vl X s = rv_vfmin_vf_list vl X (bits32 s).
Proof.
  intros vl X s H. unfold PS.vfmin_vf_list, rv_vfmin_vf_list. apply xc_W22_vmap1_ext. intros j Hj.
  apply xc_W22_fmin_elem. apply H. exact Hj.
Qed.

(* ------------------------------------------------------------------ vfmul.vf: equal up to the NaN payload (A1) *)
Lemma xc_W22_vfmul_vf_elem : forall a s, 0 <= a < 4294967296 ->
  nan_eqv (bits32 (PL.rvv_vfmul_vf (of32 a) s)) (rv_fmul a (bits32 s)).
Proof.
  intros a s Ha. unfold PL.rvv_vfmul_vf. pose proof (fp32_mul_nan_eqv (of32 a) s) as H.
  rewrite bits32_of32 in H by exact Ha. exact H.
Qed.
Lemma xc_W22_vfmul_vf_exact_unless_nan : forall a s, 0 <= a < 4294967296 ->
  isnan32 (rv_fmul a (bits32 s)) = false -> bits32 (PL.rvv_vfmul_vf (of32 a) s) = rv_fmul a (bits32 s).
Proof.
  intros a s Ha Hn. destruct (xc_W22_vfmul_vf_elem a s Ha) as [E|[H1 H2]]; [exact E|congruence].
Qed.
Lemma xc_W22_vfmul_vf_list : forall vl X s, 0 <= vl -> in_range_lanes vl X ->
  Zlength (PS.vfmul_vf_list vl X s) = vl /\ Zlength (rv_vfmul_vf_list vl X (bits32 s)) = vl /\
  (forall j, 0 <= j < vl -> nan_eqv (Znth j (PS.vfmul_vf_list vl X s) 0) (Znth j (rv_vfmul_vf_list vl X (bits32 s)) 0)).
Proof.
  intros vl X s Hvl H. split; [|split].
  - unfold PS.vfmul_vf_list, PS.vmap1. apply PS.Zlength_vgen. exact Hvl.
  - apply Zlength_vmap1. exact Hvl.
  - intros j Hj. unfold PS.vfmul_vf_list, PS.vmap1, rv_vfmul_vf_list, vmap1.
    change (PS.vgen vl (fun j0 => bits32 (PL.rvv_vfmul_vf (of32 (Znth j0 X 0)) s))) with
           (vgen vl (fun j0 => bits32 (PL.rvv_vfmul_vf (of32 (Znth j0 X 0)) s))).
    rewrite !Znth_vgen by lia. apply xc_W22_vfmul_vf_elem. apply H. exact Hj.
Qed.

(* concrete disagreement (A1): inf * 0.0 *)
Example xc_W22_vfmul_vf_counterexample :
  bits32 (PL.rvv_vfmul_vf (of32 2139095040) (of32 0)) = 2139095041 /\ rv_fmul 2139095040 (bits32 (of32 0)) = 2143289344.
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------ vle32 (memory shape: package (B) = library general form at offset 0) *)
Lemma xc_W22_vle32_list : forall vl (L : list fp32), PS.vle32_list vl L = rv_vle_f32_list vl L.
Proof. intros. reflexivity. Qed.
Lemma xc_W22_vle32_shape : forall vl n (L : list fp32), Zlength L = n ->
  rv_vle_f32_list vl (sublist 0 n L) = PS.vle32_list vl L.
Proof. intros vl n L H. rewrite (sublist_self L n (eq_sym H)). reflexivity. Qed.

(* ------------------------------------------------------------------ vncvt / vse8 *)
Lemma xc_W22_vncvt16_list : forall vl X, PS.vncvt16_list vl X = rv_vncvt_32_16_list vl X. Proof. intros. reflexivity. Qed.
Lemma xc_W22_vncvt8_list : forall vl X, PS.vncvt8_list vl X = rv_vncvt_16_8_list vl X. Proof. intros. reflexivity. Qed.
Lemma xc_W22_vse8_list : forall vl V, PS.vse8_list vl V = rv_vse_s8_list vl V. Proof. intros. reflexivity. Qed.

(* ------------------------------------------------------------------ vsetvl *)
Lemma xc_W22_vsetvl_rel : forall N avl vl, CvtLanes.Vsetvl.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.
Proof. intros. split; intro H; exact H. Qed.
Lemma xc_W22_vsetvl_of_vsl : forall N vf a, vsl_ok N vf -> 0 < a -> CvtLanes.Vsetvl.vsetvl_rel N a (vsl_app vf a).
Proof. intros N vf a H Ha. exact (vsetvl_rel_of_vsl N vf a H Ha). Qed.

(* ------------------------------------------------------------------ NaN payload independence of the final lane value *)
Lemma xc_nan_W22_vfmax_nan_operand : forall a s, Binary.is_nan 24 128 a = true -> Binary.is_nan 24 128 s = false ->
  PL.rvv_vfmax_vf a s = s.
Proof. intros a s Ha Hs. unfold PL.rvv_vfmax_vf, PL.isnan. rewrite Ha, Hs. reflexivity. Qed.
Lemma xc_nan_W22_vfmin_nan_operand : forall a s, Binary.is_nan 24 128 a = true -> Binary.is_nan 24 128 s = false ->
  PL.rvv_vfmin_vf a s = s.
Proof. intros a s Ha Hs. unfold PL.rvv_vfmin_vf, PL.isnan. rewrite Ha, Hs. reflexivity. Qed.

(* The lane value of the RVV kernel up to the integer result of vfcvt (before + zero point):
     vfcvt.x.f( vfmin( vfmax( x * scale, min_less_zp ), max_less_zp ) )  with finite (non-NaN) clamp bounds.
   Package model (QCP NaN 0x7f800001) and library model (hardware NaN 0x7fc00000) give the SAME integer for every input. *)
Definition w22_pkg_lane (x : Z) (sc minb maxb : fp32) : Z :=
  PL.rvv_vfcvt_x_f (PL.rvv_vfmin_vf (PL.rvv_vfmax_vf (PL.rvv_vfmul_vf (of32 x) sc) minb) maxb).
Definition w22_lib_lane (x sc minb maxb : Z) : Z :=
  rv_fcvt_x_f (rv_fmin (rv_fmax (rv_fmul x sc) minb) maxb).

Lemma xc_nan_W22_lane : forall x sc minb maxb : Z,
  0 <= x < 4294967296 -> 0 <= sc < 4294967296 -> 0 <= minb < 4294967296 -> 0 <= maxb < 4294967296 ->
  isnan32 minb = false -> isnan32 maxb = false ->
  w22_pkg_lane x (of32 sc) (of32 minb) (of32 maxb) = w22_lib_lane x sc minb maxb.
Proof.
  intros x sc minb maxb Hx Hsc Hmin Hmax Hnmin Hnmax.
  unfold w22_pkg_lane, w22_lib_lane.
  set (m1 := PL.rvv_vfmul_vf (of32 x) (of32 sc)).
  set (f1 := PL.rvv_vfmax_vf m1 (of32 minb)).
  pose proof (xc_W22_vfmul_vf_elem x (of32 sc) Hx) as Hm. rewrite bits32_of32 in Hm by exact Hsc. fold m1 in Hm.
  (* vfmax *)
  assert (E1 : bits32 f1 = rv_fmax (rv_fmul x sc) minb).
  { unfold f1. pose proof (xc_W22_fmax_elem (bits32 m1) (of32 minb) (bits32_range m1)) as H1.
    rewrite of32_bits32 in H1. rewrite H1. rewrite bits32_of32 by exact Hmin.
    apply xc_nan_rv_fmax_congr_l; [exact Hm | exact Hnmin]. }
  (* vfmin *)
  assert (E2 : bits32 (PL.rvv_vfmin_vf f1 (of32 maxb)) = rv_fmin (rv_fmax (rv_fmul x sc) minb) maxb).
  { pose proof (xc_W22_fmin_elem (bits32 f1) (of32 maxb) (bits32_range f1)) as H2.
    rewrite of32_bits32 in H2. rewrite H2. rewrite bits32_of32 by exact Hmax. rewrite E1. reflexivity. }
  (* vfcvt *)
  pose proof (xc_W22_vfcvt_x_f_elem (bits32 (PL.rvv_vfmin_vf f1 (of32 maxb)))) as H3. rewrite of32_bits32 in H3.
  rewrite H3. rewrite E2. reflexivity.
Qed.
