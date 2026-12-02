(* Cross-check W09 (f32-velu RVV contracts, contracts/rvv/Lanes.v, logical VektoRvvW09.Lanes) against the unified library RvvModel.v.
   Conventions of the correspondence:
   - W09 float lists hold fp32 values; a register FVec.full(p, n, L) is UIntArray.full(p, n, map bits_of_fp32 L), so a W09 float result
     list F corresponds to the library list `map bits32 F`;
   - W09 vint32m2/vbool lanes are signed (IntArray); the library cells are unsigned: signed list S <-> cell list map u32 S;
   - the "active lane" lists have length vl; hypotheses 0 <= vl <= Zlength(inputs) are the contracts' domain (vl <= N = Zlength of registers). *)
From Coq Require Import ZArith List Lia Bool Eqdep_dec.
From AUXLib Require Import ListLib.
From Flocq.IEEE754 Require Import Binary Bits.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From XCC Require Import XCHelp.
Require VektoRvvW09.Lanes.
Module W9 := VektoRvvW09.Lanes.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ NaN choosers coincide *)
Lemma xc_W09_exist_nan_eq : forall (a b : fp32) (pa : Binary.is_nan 24 128 a = true) (pb : Binary.is_nan 24 128 b = true),
  a = b -> exist (fun x : fp32 => Binary.is_nan 24 128 x = true) a pa = exist _ b pb.
Proof. intros a b pa pb H. subst b. f_equal. apply UIP_dec. apply Bool.bool_dec. Qed.

Lemma xc_W09_rv_nan : W9.rv_nan = rv_nan.
Proof.
  unfold W9.rv_nan, rv_nan. replace W9.rv_nan_pl with rv_nan_pl by reflexivity.
  f_equal. apply UIP_dec. apply Bool.bool_dec.
Qed.
Lemma nan1_eq : forall x, W9.rv_nan1 x = rv_nan1 x.
Proof. intros x. unfold W9.rv_nan1, rv_nan1. apply xc_W09_exist_nan_eq. exact xc_W09_rv_nan. Qed.
Lemma nan2_eq : forall x y, W9.rv_nan2 x y = rv_nan2 x y.
Proof. intros x y. unfold W9.rv_nan2, rv_nan2. apply xc_W09_exist_nan_eq. exact xc_W09_rv_nan. Qed.
Lemma nan3_eq : forall x y z, W9.rv_nan3 x y z = rv_nan3 x y z.
Proof. intros x y z. unfold W9.rv_nan3, rv_nan3. apply xc_W09_exist_nan_eq. exact xc_W09_rv_nan. Qed.

(* ------------------------------------------------------------------ scalar lane operations (fp32 in W09, bit patterns in the library) *)
Lemma xc_W09_lane_fadd : forall a b, bits32 (W9.rv_fadd a b) = rv_fadd (bits32 a) (bits32 b).
Proof.
  intros a b. unfold W9.rv_fadd, rv_fadd. rewrite !of32_bits32. f_equal. unfold Binary.Bplus. f_equal. apply nan2_eq.
Qed.
Lemma xc_W09_lane_fsub : forall a b, bits32 (W9.rv_fsub a b) = rv_fsub (bits32 a) (bits32 b).
Proof.
  intros a b. unfold W9.rv_fsub, rv_fsub. rewrite !of32_bits32. f_equal. unfold Binary.Bminus. f_equal. apply nan2_eq.
Qed.
Lemma xc_W09_lane_fmul : forall a b, bits32 (W9.rv_fmul a b) = rv_fmul (bits32 a) (bits32 b).
Proof.
  intros a b. unfold W9.rv_fmul, rv_fmul. rewrite !of32_bits32. f_equal. unfold Binary.Bmult. f_equal. apply nan2_eq.
Qed.
Lemma xc_W09_lane_ffma : forall a b c, bits32 (W9.rv_ffma a b c) = rv_ffma (bits32 a) (bits32 b) (bits32 c).
Proof.
  intros a b c. unfold W9.rv_ffma, rv_ffma. rewrite !of32_bits32. f_equal. unfold Binary.Bfma. f_equal. apply nan3_eq.
Qed.
Lemma bopp_eq : forall c, Binary.Bopp 24 128 W9.rv_nan1 c = Binary.Bopp 24 128 rv_nan1 c.
Proof.
  intros c. destruct c as [s|s|s pl H|s m e H]; try reflexivity.
  simpl. f_equal. apply nan1_eq.
Qed.
Lemma xc_W09_lane_ffms : forall a b c, bits32 (W9.rv_ffms a b c) = rv_ffms (bits32 a) (bits32 b) (bits32 c).
Proof.
  intros a b c. unfold W9.rv_ffms, rv_ffms. rewrite !of32_bits32. rewrite (bopp_eq c).
  f_equal. unfold Binary.Bfma. f_equal. apply nan3_eq.
Qed.
Lemma xc_W09_lane_flt : forall a b, W9.b2z (W9.rv_flt a b) = rv_flt (bits32 a) (bits32 b).
Proof.
  intros a b. unfold W9.rv_flt, rv_flt, W9.b2z. rewrite !of32_bits32.
  destruct (Binary.Bcompare 24 128 a b) as [[| |]|]; reflexivity.
Qed.

(* ------------------------------------------------------------------ W09's prefix helpers = the library's vgen *)
Lemma w9_vmap1_vgen : forall {A B : Type} (f : A -> B) (d : A) vl (X : list A),
  0 <= vl <= Zlength X -> W9.vmap1 f vl X = vgen vl (fun j => f (Znth j X d)).
Proof.
  intros A B f d vl X H. unfold W9.vmap1, vgen.
  apply (list_extA (f d)).
  - rewrite Zlength_mapA, Zlength_sublist0A by lia. unfold vgen. rewrite Zlength_mapA, Zlength_correct, Zseq_length. lia.
  - intros i Hi. rewrite Zlength_mapA, Zlength_sublist0A in Hi by lia.
    rewrite (Znth_mapA f (sublist 0 vl X) i d) by (rewrite Zlength_sublist0A; lia).
    rewrite Znth_sublist0A by lia.
    change (map (fun j => f (Znth j X d)) (Zseq 0 (Z.to_nat vl))) with (vgen vl (fun j => f (Znth j X d))).
    rewrite Znth_vgen by lia. reflexivity.
Qed.

Lemma Znth_combine_sub : forall {A B : Type} (X : list A) (Y : list B) vl i d1 d2,
  0 <= vl <= Zlength X -> vl <= Zlength Y -> 0 <= i < vl ->
  Znth i (combine (sublist 0 vl X) (sublist 0 vl Y)) (d1, d2) = (Znth i X d1, Znth i Y d2).
Proof.
  intros A B X Y vl i d1 d2 H1 H2 Hi. unfold Znth.
  rewrite combine_nth.
  - f_equal; (change (Z.to_nat 0) with 0%nat; unfold sublist; change (Z.to_nat 0) with 0%nat; rewrite skipn_O;
      rewrite nth_firstn; [reflexivity | lia]).
  - unfold sublist. change (Z.to_nat 0) with 0%nat. rewrite !skipn_O, !length_firstn.
    rewrite !Zlength_correct in *. lia.
Qed.

Lemma w9_vmap2_vgen : forall {A B C : Type} (f : A -> B -> C) (d1 : A) (d2 : B) vl (X : list A) (Y : list B),
  0 <= vl <= Zlength X -> vl <= Zlength Y -> W9.vmap2 f vl X Y = vgen vl (fun j => f (Znth j X d1) (Znth j Y d2)).
Proof.
  intros A B C f d1 d2 vl X Y H1 H2. unfold W9.vmap2.
  apply (list_extA (f d1 d2)).
  - rewrite Zlength_mapA. rewrite Zlength_vgen by lia. rewrite Zlength_correct, length_combine.
    unfold sublist. change (Z.to_nat 0) with 0%nat. rewrite !skipn_O, !length_firstn.
    rewrite !Zlength_correct in *. lia.
  - intros i Hi.
    assert (Hv : Zlength (vgen vl (fun j => f (Znth j X d1) (Znth j Y d2))) = vl) by (apply Zlength_vgen; lia).
    assert (Hlen : Zlength (map (fun p : A * B => f (fst p) (snd p)) (combine (sublist 0 vl X) (sublist 0 vl Y))) = vl).
    { rewrite Zlength_mapA, Zlength_correct, length_combine. unfold sublist. change (Z.to_nat 0) with 0%nat.
      rewrite !skipn_O, !length_firstn. rewrite !Zlength_correct in *. lia. }
    rewrite Hlen in Hi.
    rewrite (Znth_mapA (fun p : A * B => f (fst p) (snd p)) _ i (d1, d2)) by (rewrite Zlength_correct, length_combine;
      unfold sublist; change (Z.to_nat 0) with 0%nat; rewrite !skipn_O, !length_firstn; rewrite !Zlength_correct in *; lia).
    rewrite Znth_combine_sub by lia. simpl. rewrite Znth_vgen by lia. reflexivity.
Qed.

Lemma Znth_combine3_sub : forall {A B C : Type} (X : list A) (Y : list B) (W : list C) vl i d1 d2 d3,
  0 <= vl <= Zlength X -> vl <= Zlength Y -> vl <= Zlength W -> 0 <= i < vl ->
  Znth i (combine (sublist 0 vl X) (combine (sublist 0 vl Y) (sublist 0 vl W))) (d1, (d2, d3)) =
    (Znth i X d1, (Znth i Y d2, Znth i W d3)).
Proof.
  intros A B C X Y W vl i d1 d2 d3 H1 H2 H3 Hi. unfold Znth.
  rewrite combine_nth.
  - f_equal.
    + unfold sublist. change (Z.to_nat 0) with 0%nat. rewrite skipn_O, nth_firstn; [reflexivity | lia].
    + rewrite combine_nth.
      * f_equal; unfold sublist; change (Z.to_nat 0) with 0%nat; rewrite skipn_O, nth_firstn; [reflexivity | lia | | ];
          [reflexivity | lia].
      * unfold sublist. change (Z.to_nat 0) with 0%nat. rewrite !skipn_O, !length_firstn. rewrite !Zlength_correct in *. lia.
  - unfold sublist. change (Z.to_nat 0) with 0%nat. rewrite !skipn_O, length_combine, !length_firstn.
    rewrite !Zlength_correct in *. lia.
Qed.

Lemma w9_vmap3_vgen : forall {A B C D : Type} (f : A -> B -> C -> D) (d1 : A) (d2 : B) (d3 : C) vl (X : list A) (Y : list B) (W : list C),
  0 <= vl <= Zlength X -> vl <= Zlength Y -> vl <= Zlength W ->
  W9.vmap3 f vl X Y W = vgen vl (fun j => f (Znth j X d1) (Znth j Y d2) (Znth j W d3)).
Proof.
  intros A B C D f d1 d2 d3 vl X Y W H1 H2 H3. unfold W9.vmap3.
  assert (Hlen : length (combine (sublist 0 vl X) (combine (sublist 0 vl Y) (sublist 0 vl W))) = Z.to_nat vl).
  { rewrite length_combine, length_combine. unfold sublist. change (Z.to_nat 0) with 0%nat.
    rewrite !skipn_O, !length_firstn. rewrite !Zlength_correct in *. lia. }
  apply (list_extA (f d1 d2 d3)).
  - rewrite Zlength_mapA. rewrite Zlength_vgen by lia. rewrite Zlength_correct, Hlen. lia.
  - intros i Hi.
    rewrite Zlength_mapA, Zlength_correct, Hlen in Hi.
    rewrite (Znth_mapA (fun p : A * (B * C) => f (fst p) (fst (snd p)) (snd (snd p))) _ i (d1, (d2, d3)))
      by (rewrite Zlength_correct, Hlen; lia).
    rewrite Znth_combine3_sub by lia. simpl. rewrite Znth_vgen by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ generic list helpers *)
Lemma vgen_ext : forall {A : Type} (d : A) vl (g1 g2 : Z -> A),
  0 <= vl -> (forall j, 0 <= j < vl -> g1 j = g2 j) -> vgen vl g1 = vgen vl g2.
Proof.
  intros A d vl g1 g2 H Hj. apply (list_extA d).
  - rewrite !Zlength_vgen by lia. reflexivity.
  - intros i Hi. rewrite Zlength_vgen in Hi by lia. rewrite !Znth_vgen by lia. apply Hj. lia.
Qed.
Lemma map_vgen : forall {A B : Type} (h : A -> B) vl (g : Z -> A), map h (vgen vl g) = vgen vl (fun j => h (g j)).
Proof. intros. unfold vgen. rewrite map_map. reflexivity. Qed.
Lemma Zb : forall (A : list fp32) j, 0 <= j < Zlength A -> Znth j (map bits32 A) 0 = bits32 (Znth j A fp32_zero).
Proof. intros A j H. apply (Znth_mapA bits32 A j fp32_zero 0). exact H. Qed.
Lemma bits32_fp32_zero : bits32 fp32_zero = 0.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ float arithmetic *)
Lemma xc_W09_vfmul_vf : forall c vl A, 0 <= vl <= Zlength A ->
  map bits32 (W9.vfmul_vf c vl A) = rv_vfmul_vf_list vl (map bits32 A) (bits32 c).
Proof.
  intros c vl A H. unfold W9.vfmul_vf. rewrite (w9_vmap1_vgen _ fp32_zero) by lia. rewrite map_vgen.
  unfold rv_vfmul_vf_list, vmap1. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite Zb by lia. apply xc_W09_lane_fmul.
Qed.

Lemma xc_W09_vfsub_vf : forall c vl A, 0 <= vl <= Zlength A ->
  map bits32 (W9.vfsub_vf c vl A) = rv_vfsub_vf_list vl (map bits32 A) (bits32 c).
Proof.
  intros c vl A H. unfold W9.vfsub_vf. rewrite (w9_vmap1_vgen _ fp32_zero) by lia. rewrite map_vgen.
  unfold rv_vfsub_vf_list, vmap1. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite Zb by lia. apply xc_W09_lane_fsub.
Qed.

Lemma xc_W09_vfmul_vv : forall vl A B, 0 <= vl <= Zlength A -> vl <= Zlength B ->
  map bits32 (W9.vfmul_vv vl A B) = rv_vfmul_vv_list vl (map bits32 A) (map bits32 B).
Proof.
  intros vl A B H1 H2. unfold W9.vfmul_vv. rewrite (w9_vmap2_vgen _ fp32_zero fp32_zero) by lia. rewrite map_vgen.
  unfold rv_vfmul_vv_list, vmap2. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite !Zb by lia. apply xc_W09_lane_fmul.
Qed.

Lemma xc_W09_vfmacc_vf : forall c vl D A, 0 <= vl <= Zlength D -> vl <= Zlength A ->
  map bits32 (W9.vfmacc_vf c vl D A) = rv_vfmacc_vf_list vl (map bits32 D) (map bits32 A) (bits32 c).
Proof.
  intros c vl D A H1 H2. unfold W9.vfmacc_vf. rewrite (w9_vmap2_vgen _ fp32_zero fp32_zero) by lia. rewrite map_vgen.
  unfold rv_vfmacc_vf_list, vmap2. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite !Zb by lia. apply xc_W09_lane_ffma.
Qed.

Lemma xc_W09_vfmadd_vf : forall c vl D A, 0 <= vl <= Zlength D -> vl <= Zlength A ->
  map bits32 (W9.vfmadd_vf c vl D A) = rv_vfmadd_vf_list vl (map bits32 D) (map bits32 A) (bits32 c).
Proof.
  intros c vl D A H1 H2. unfold W9.vfmadd_vf. rewrite (w9_vmap2_vgen _ fp32_zero fp32_zero) by lia. rewrite map_vgen.
  unfold rv_vfmadd_vf_list, vmap2. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite !Zb by lia. apply xc_W09_lane_ffma.
Qed.

Lemma xc_W09_vfmsub_vf : forall c vl D A, 0 <= vl <= Zlength D -> vl <= Zlength A ->
  map bits32 (W9.vfmsub_vf c vl D A) = rv_vfmsub_vf_list vl (map bits32 D) (map bits32 A) (bits32 c).
Proof.
  intros c vl D A H1 H2. unfold W9.vfmsub_vf. rewrite (w9_vmap2_vgen _ fp32_zero fp32_zero) by lia. rewrite map_vgen.
  unfold rv_vfmsub_vf_list, vmap2. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite !Zb by lia. apply xc_W09_lane_ffms.
Qed.

Lemma xc_W09_vfmacc_vv : forall vl D A B, 0 <= vl <= Zlength D -> vl <= Zlength A -> vl <= Zlength B ->
  map bits32 (W9.vfmacc_vv vl D A B) = rv_vfmacc_vv_list vl (map bits32 D) (map bits32 A) (map bits32 B).
Proof.
  intros vl D A B H1 H2 H3. unfold W9.vfmacc_vv. rewrite (w9_vmap3_vgen _ fp32_zero fp32_zero fp32_zero) by lia. rewrite map_vgen.
  unfold rv_vfmacc_vv_list, vmap3. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite !Zb by lia. apply xc_W09_lane_ffma.
Qed.

Lemma xc_W09_vfmadd_vv : forall vl D A B, 0 <= vl <= Zlength D -> vl <= Zlength A -> vl <= Zlength B ->
  map bits32 (W9.vfmadd_vv vl D A B) = rv_vfmadd_vv_list vl (map bits32 D) (map bits32 A) (map bits32 B).
Proof.
  intros vl D A B H1 H2 H3. unfold W9.vfmadd_vv. rewrite (w9_vmap3_vgen _ fp32_zero fp32_zero fp32_zero) by lia. rewrite map_vgen.
  unfold rv_vfmadd_vv_list, vmap3. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite !Zb by lia. apply xc_W09_lane_ffma.
Qed.

(* ------------------------------------------------------------------ moves *)
Lemma xc_W09_vfmv_v_f : forall c vl, 0 <= vl ->
  map bits32 (W9.vfmv_v_f c vl) = rv_vfmv_v_f_list vl (bits32 c).
Proof.
  intros c vl H. unfold W9.vfmv_v_f, rv_vfmv_v_f_list. apply (list_extA 0).
  - rewrite Zlength_mapA, Zlength_vgen by lia. rewrite Zlength_correct, repeat_length. lia.
  - intros i Hi. rewrite Zlength_mapA, Zlength_correct, repeat_length in Hi.
    rewrite (Znth_mapA bits32 _ i c 0) by (rewrite Zlength_correct, repeat_length; lia).
    rewrite Znth_vgen by lia. rewrite (Znth_repeat_lt c (Z.to_nat vl) i c) by lia. reflexivity.
Qed.

(* vfslide1up_vf: equal for vl >= 1; at vl = 0 the W09 list has length 1 (see xc_W09_vfslide1up_vl0) *)
Lemma xc_W09_vfslide1up_vf : forall c vl A, 1 <= vl <= Zlength A ->
  map bits32 (W9.vfslide1up_vf c vl A) = rv_vfslide1up_vf_list vl (map bits32 A) (bits32 c).
Proof.
  intros c vl A H. unfold W9.vfslide1up_vf, rv_vfslide1up_vf_list. apply (list_extA 0).
  - rewrite Zlength_mapA, Zlength_vgen by lia. rewrite Zlength_cons, Zlength_sublist0A by lia. lia.
  - intros i Hi. rewrite Zlength_mapA, Zlength_cons, Zlength_sublist0A in Hi by lia.
    rewrite Znth_vgen by lia. simpl map.
    destruct (Z.eq_dec i 0) as [->|Hn].
    + simpl. reflexivity.
    + rewrite (proj2 (Z.eqb_neq _ _)) by lia.
      rewrite (Znth_cons 0 i) by lia.
      rewrite (Znth_mapA bits32 (sublist 0 (vl - 1) A) (i - 1) fp32_zero 0) by (rewrite Zlength_sublist0A; lia).
      rewrite Znth_sublist0A by lia. rewrite Zb by lia. reflexivity.
Qed.

Example xc_W09_vfslide1up_vl0 : Zlength (W9.vfslide1up_vf fp32_zero 0 (repeat fp32_zero 8)) = 1
  /\ Zlength (rv_vfslide1up_vf_list 0 (repeat 0 8) 0) = 0.
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------ compare / merge *)
Lemma xc_W09_vmflt_vf : forall c vl A, 0 <= vl <= Zlength A ->
  W9.vmflt_vf c vl A = rv_vmflt_vf_list vl (map bits32 A) (bits32 c).
Proof.
  intros c vl A H. unfold W9.vmflt_vf. rewrite (w9_vmap1_vgen _ fp32_zero) by lia.
  unfold rv_vmflt_vf_list, vmap1. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite Zb by lia. apply xc_W09_lane_flt.
Qed.

Lemma s32_u32_id : forall a, -2147483648 <= a < 2147483648 -> s32 (u32 a) = a.
Proof.
  intros a H. unfold s32, u32. rewrite Zmod_mod.
  destruct (Z_lt_ge_dec a 0).
  - replace (a mod 4294967296) with (a + 4294967296) by (apply Z.mod_unique_pos with (q := -1); lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. lia.
  - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma s32_id : forall a, -2147483648 <= a < 2147483648 -> s32 a = a.
Proof.
  intros a H. unfold s32.
  destruct (Z_lt_ge_dec a 0).
  - replace (a mod 4294967296) with (a + 4294967296) by (apply Z.mod_unique_pos with (q := -1); lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. lia.
  - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

(* IntArray (signed) lanes S of W09 <-> unsigned cells map u32 S *)
Lemma xc_W09_vmslt_vx_i32 : forall c vl A, -2147483648 <= c < 2147483648 -> 0 <= vl <= Zlength A ->
  (forall j, 0 <= j < vl -> -2147483648 <= Znth j A 0 < 2147483648) ->
  W9.vmslt_vx_i32 c vl A = rv_vmslt_vx_list vl (map u32 A) c.
Proof.
  intros c vl A Hc H Hr. unfold W9.vmslt_vx_i32. rewrite (w9_vmap1_vgen _ 0) by lia.
  unfold rv_vmslt_vx_list, vmap1. apply (vgen_ext 0); [lia|]. intros j Hj.
  rewrite (Znth_map_Z u32 A j 0 0) by lia. unfold rv_slt32. rewrite s32_u32_id by (apply Hr; lia).
  rewrite s32_id by lia. reflexivity.
Qed.

Lemma xc_W09_vfmerge_vfm : forall c vl A M, 0 <= vl <= Zlength A -> vl <= Zlength M ->
  map bits32 (W9.vfmerge_vfm c vl A M) = rv_vfmerge_vfm_list vl (map bits32 A) (bits32 c) M.
Proof.
  intros c vl A M H1 H2. unfold W9.vfmerge_vfm. rewrite (w9_vmap2_vgen _ fp32_zero 0) by lia. rewrite map_vgen.
  unfold rv_vfmerge_vfm_list, vmap2. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite Zb by lia.
  destruct (Znth j M 0 =? 0); reflexivity.
Qed.

Lemma xc_W09_vmerge_vvm : forall vl A B M, 0 <= vl <= Zlength A -> vl <= Zlength B -> vl <= Zlength M ->
  map bits32 (W9.vmerge_vvm vl A B M) = rv_vmerge_vvm_list vl (map bits32 A) (map bits32 B) M.
Proof.
  intros vl A B M H1 H2 H3. unfold W9.vmerge_vvm. rewrite (w9_vmap3_vgen _ fp32_zero fp32_zero 0) by lia. rewrite map_vgen.
  unfold rv_vmerge_vvm_list, vmap3. apply (vgen_ext 0); [lia|]. intros j Hj. rewrite !Zb by lia.
  destruct (Znth j M 0 =? 0); reflexivity.
Qed.

(* ------------------------------------------------------------------ reinterpret (whole register) *)
Lemma xc_W09_vreinterpret_f32_u32 : forall A, W9.vreinterpret_f32_u32 A = rv_vreinterpret (map bits32 A).
Proof. intros A. reflexivity. Qed.

Lemma xc_W09_vreinterpret_u32_f32 : forall A, Forall (fun z => 0 <= z < 4294967296) A ->
  map bits32 (W9.vreinterpret_u32_f32 A) = rv_vreinterpret A.
Proof.
  intros A H. unfold W9.vreinterpret_u32_f32, rv_vreinterpret. rewrite map_map.
  rewrite <- (map_id A) at 2. apply map_ext_in. intros a Ha. rewrite Forall_forall in H.
  unfold bits32, bits_of_fp32. exact (bits32_of32 a (H a Ha)).
Qed.

Lemma s32of_s32 : forall z, 0 <= z < 4294967296 -> W9.s32_of_u32 z = s32 z.
Proof.
  intros z H. unfold W9.s32_of_u32, s32, W9.u32_mod. rewrite Z.mod_small by lia.
  destruct (Z_lt_dec z 2147483648).
  - rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.

(* signed lanes S of W09 <-> cells: W09 IntArray lane = signed reading of the library cell *)
Lemma xc_W09_vreinterpret_f32_i32 : forall A,
  W9.vreinterpret_f32_i32 A = map s32 (rv_vreinterpret (map bits32 A)).
Proof.
  intros A. unfold W9.vreinterpret_f32_i32, rv_vreinterpret. rewrite map_map. apply map_ext. intros a.
  rewrite s32of_s32; [reflexivity|]. apply bits32_range.
Qed.

(* ------------------------------------------------------------------ integer *)
Lemma xc_W09_vadd_vv_u32 : forall vl A B, 0 <= vl <= Zlength A -> vl <= Zlength B ->
  W9.vadd_vv_u32 vl A B = rv_vadd_vv_u32_list vl A B.
Proof.
  intros vl A B H1 H2. unfold W9.vadd_vv_u32. rewrite (w9_vmap2_vgen _ 0 0) by lia.
  unfold rv_vadd_vv_u32_list, vmap2. apply (vgen_ext 0); [lia|]. intros j Hj. reflexivity.
Qed.

Lemma xc_W09_vand_vx_u32 : forall m vl A, 0 <= m < 4294967296 -> 0 <= vl <= Zlength A ->
  W9.vand_vx_u32 m vl A = rv_vand_vx_u32_list vl A m.
Proof.
  intros m vl A Hm H. unfold W9.vand_vx_u32. rewrite (w9_vmap1_vgen _ 0) by lia.
  unfold rv_vand_vx_u32_list, vmap1. apply (vgen_ext 0); [lia|]. intros j Hj.
  unfold rv_and32, u32. rewrite Z.mod_small by lia. reflexivity.
Qed.

(* the library reduces the shift amount mod 32 (hardware: low 5 bits); W09's contract requires 0 <= sh < 32 *)
Lemma xc_W09_vsll_vx_u32 : forall sh vl A, 0 <= sh < 32 -> 0 <= vl <= Zlength A ->
  W9.vsll_vx_u32 sh vl A = rv_vsll_vx_u32_list vl A sh.
Proof.
  intros sh vl A Hs H. unfold W9.vsll_vx_u32. rewrite (w9_vmap1_vgen _ 0) by lia.
  unfold rv_vsll_vx_u32_list, vmap1. apply (vgen_ext 0); [lia|]. intros j Hj.
  unfold rv_sll32, u32, W9.u32_wrap, W9.u32_mod. rewrite (Z.mod_small sh 32) by lia. reflexivity.
Qed.

(* outside W09's domain the two differ (W09 formula for sh = 32); the real instruction takes the low 5 bits (library difftest
   covers shift amounts 32, 33, 63, 64, 65, 100) *)
Example xc_W09_vsll_shift32 : W9.vsll_vx_u32 32 1 [1] = [0] /\ rv_vsll_vx_u32_list 1 [1] 32 = [1].
Proof. split; vm_compute; reflexivity. Qed.

Lemma xc_W09_vrgather_vv_f32 : forall n vl A I, 0 <= vl <= Zlength I -> n <= Zlength A ->
  (forall j, 0 <= j < vl -> 0 <= Znth j I 0) ->
  map bits32 (W9.vrgather_vv_f32 n vl A I) = rv_vrgather_vv_list n vl (map bits32 A) I.
Proof.
  intros n vl A I H1 H2 Hn. unfold W9.vrgather_vv_f32. rewrite (w9_vmap1_vgen _ 0) by lia. rewrite map_vgen.
  unfold rv_vrgather_vv_list. apply (vgen_ext 0); [lia|]. intros j Hj.
  destruct (Z_lt_dec (Znth j I 0) n).
  - rewrite (proj2 (Z.ltb_lt _ _)) by lia. rewrite Zb by (specialize (Hn j ltac:(lia)); lia). reflexivity.
  - rewrite (proj2 (Z.ltb_ge _ _)) by lia. apply bits32_fp32_zero.
Qed.

Lemma xc_W09_vsetvl_rel : forall N avl vl, W9.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.
Proof. intros. unfold W9.vsetvl_rel, vsetvl_rel. tauto. Qed.

(* ------------------------------------------------------------------ memory shapes (W09 shape (A): exact extent; library shape (B)/(C)) *)
Lemma xc_W09_vle_shape : forall (X : list fp32) vl, Zlength X = vl -> 0 <= vl ->
  rv_vle_f32_list vl X = map bits32 X.
Proof.
  intros X vl H0 H1. unfold rv_vle_f32_list. apply (list_extA 0).
  - rewrite Zlength_vgen, Zlength_mapA by lia. lia.
  - intros i Hi. rewrite Zlength_vgen in Hi by lia. rewrite Znth_vgen by lia.
    rewrite (Znth_mapA bits32 X i (of32 0) 0) by lia. reflexivity.
Qed.

Lemma xc_W09_vse_shape : forall (A : list fp32) vl, 0 <= vl <= Zlength A ->
  rv_vse_f32_list vl (map bits32 A) = sublist 0 vl A.
Proof.
  intros A vl H. unfold rv_vse_f32_list. apply (list_extA (of32 0)).
  - rewrite Zlength_vgen, Zlength_sublist0A by lia. reflexivity.
  - intros i Hi. rewrite Zlength_vgen in Hi by lia. rewrite Znth_vgen by lia.
    rewrite Znth_sublist0A by lia. rewrite (Znth_mapA bits32 A i (of32 0) 0) by lia. apply of32_bits32.
Qed.
