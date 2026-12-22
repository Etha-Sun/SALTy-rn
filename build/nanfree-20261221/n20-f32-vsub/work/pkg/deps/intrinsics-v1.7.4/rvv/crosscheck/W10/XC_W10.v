(* Cross-check W10 (f32-vsigmoid RVV contracts: RvvLanes.v lane functions, RvvLists.v list functions; logical SigLanes) against the
   unified library.  W10 registers are UIntArray bit lanes, exactly the library's cells (no representation change), W10's float
   scalars are fp32 values (library: bit patterns, bits32 s).
   Results:
   - exact equality (for inputs in the cell domain [0, 2^32)): vor_vx, vsll_vx, vmflt_vf, vmslt_vx, vfmerge_vfm, vmerge_vvm,
     3 x vreinterpret, vle32, vse32, vsetvl_rel;
   - equality up to the NaN payload (Forall2 nan_eqv), plus a concrete input on which they differ: vfadd_vv, vfadd_vf, vfsub_vf,
     vfrsub_vf, vfmul_vv, vfmul_vf, vfdiv_vv (W10 uses QCP FloatLib fp32_*: NaN = 0x7f800001; hardware and library: 0x7fc00000). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From XCC Require Import XCHelp.
Require SigLanes.LaneBase SigLanes.RvvLanes SigLanes.RvvLists SigLanes.Vsetvl.
Module W10B := SigLanes.LaneBase.
Module W10L := SigLanes.RvvLanes.
Module W10R := SigLanes.RvvLists.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ helpers *)
Lemma Forall2_vgen : forall {A B : Type} (R : A -> B -> Prop) vl (g1 : Z -> A) (g2 : Z -> B),
  (forall j, 0 <= j < vl -> R (g1 j) (g2 j)) -> Forall2 R (vgen vl g1) (vgen vl g2).
Proof.
  intros A B R vl g1 g2 H. unfold vgen.
  assert (G : forall n s, (forall j, s <= j < s + Z.of_nat n -> R (g1 j) (g2 j)) ->
                          Forall2 R (map g1 (Zseq s n)) (map g2 (Zseq s n))).
  { induction n as [|n IH]; intros s Hs; simpl; constructor.
    - apply Hs. lia.
    - apply IH. intros j Hj. apply Hs. lia. }
  apply G. intros j Hj. apply H. lia.
Qed.

Lemma vgen_ext : forall {A : Type} (d : A) vl (g1 g2 : Z -> A),
  0 <= vl -> (forall j, 0 <= j < vl -> g1 j = g2 j) -> vgen vl g1 = vgen vl g2.
Proof.
  intros A d vl g1 g2 H Hj. apply (list_extA d).
  - rewrite !Zlength_vgen by lia. reflexivity.
  - intros i Hi. rewrite Zlength_vgen in Hi by lia. rewrite !Znth_vgen by lia. apply Hj. lia.
Qed.

Definition cell (z : Z) : Prop := 0 <= z < 4294967296.

Lemma b2z_eq : forall b, W10R.b2z b = b2z b.
Proof. intros b. reflexivity. Qed.
Lemma of32_eq : forall z, W10B.of32 z = of32 z.
Proof. reflexivity. Qed.
Lemma bits32_eq : forall x, W10B.bits32 x = bits32 x.
Proof. reflexivity. Qed.
Lemma bits_of32_cell : forall z, cell z -> bits32 (of32 z) = z.
Proof. intros z H. apply bits32_of32. exact H. Qed.

(* ------------------------------------------------------------------ lane level, NaN-sensitive operations: equal up to nan_eqv *)
Lemma lane_fadd : forall a b, nan_eqv (bits32 (W10L.rvv_vfadd_vv (of32 a) (of32 b))) (rv_fadd a b).
Proof.
  intros a b. unfold W10L.rvv_vfadd_vv. pose proof (fp32_add_nan_eqv (of32 a) (of32 b)) as H.
  unfold rv_fadd in *. rewrite !of32_bits32 in H. exact H.
Qed.
Lemma lane_fsub : forall a b, nan_eqv (bits32 (fp32_sub (of32 a) (of32 b))) (rv_fsub a b).
Proof.
  intros a b. pose proof (fp32_sub_nan_eqv (of32 a) (of32 b)) as H.
  unfold rv_fsub in *. rewrite !of32_bits32 in H. exact H.
Qed.
Lemma lane_fmul : forall a b, nan_eqv (bits32 (fp32_mul (of32 a) (of32 b))) (rv_fmul a b).
Proof.
  intros a b. pose proof (fp32_mul_nan_eqv (of32 a) (of32 b)) as H.
  unfold rv_fmul in *. rewrite !of32_bits32 in H. exact H.
Qed.
Lemma lane_fdiv : forall a b, nan_eqv (bits32 (fp32_div (of32 a) (of32 b))) (rv_fdiv a b).
Proof.
  intros a b. pose proof (fp32_div_nan_eqv (of32 a) (of32 b)) as H.
  unfold rv_fdiv in *. rewrite !of32_bits32 in H. exact H.
Qed.

(* ------------------------------------------------------------------ list level: arithmetic (no range hypothesis needed) *)
Lemma xc_W10_vfadd_vv_list : forall vl X Y,
  Forall2 nan_eqv (W10R.vfadd_vv_list vl X Y) (rv_vfadd_vv_list vl X Y).
Proof.
  intros. unfold W10R.vfadd_vv_list, W10R.vmap2, rv_vfadd_vv_list, vmap2. apply Forall2_vgen. intros j Hj.
  apply lane_fadd.
Qed.
Lemma xc_W10_vfadd_vf_list : forall vl X (s : fp32),
  Forall2 nan_eqv (W10R.vfadd_vf_list vl X s) (rv_vfadd_vf_list vl X (bits32 s)).
Proof.
  intros. unfold W10R.vfadd_vf_list, W10R.vmap1, rv_vfadd_vf_list, vmap1. apply Forall2_vgen. intros j Hj.
  pose proof (lane_fadd (Znth j X 0) (bits32 s)) as H. rewrite of32_bits32 in H. exact H.
Qed.
Lemma xc_W10_vfsub_vf_list : forall vl X (s : fp32),
  Forall2 nan_eqv (W10R.vfsub_vf_list vl X s) (rv_vfsub_vf_list vl X (bits32 s)).
Proof.
  intros. unfold W10R.vfsub_vf_list, W10R.vmap1, rv_vfsub_vf_list, vmap1. apply Forall2_vgen. intros j Hj.
  pose proof (lane_fsub (Znth j X 0) (bits32 s)) as H. rewrite of32_bits32 in H. exact H.
Qed.
Lemma xc_W10_vfrsub_vf_list : forall vl X (s : fp32),
  Forall2 nan_eqv (W10R.vfrsub_vf_list vl X s) (rv_vfrsub_vf_list vl X (bits32 s)).
Proof.
  intros. unfold W10R.vfrsub_vf_list, W10R.vmap1, rv_vfrsub_vf_list, vmap1. apply Forall2_vgen. intros j Hj.
  pose proof (lane_fsub (bits32 s) (Znth j X 0)) as H. rewrite of32_bits32 in H. exact H.
Qed.
Lemma xc_W10_vfmul_vv_list : forall vl X Y,
  Forall2 nan_eqv (W10R.vfmul_vv_list vl X Y) (rv_vfmul_vv_list vl X Y).
Proof.
  intros. unfold W10R.vfmul_vv_list, W10R.vmap2, rv_vfmul_vv_list, vmap2. apply Forall2_vgen. intros j Hj.
  apply lane_fmul.
Qed.
Lemma xc_W10_vfmul_vf_list : forall vl X (s : fp32),
  Forall2 nan_eqv (W10R.vfmul_vf_list vl X s) (rv_vfmul_vf_list vl X (bits32 s)).
Proof.
  intros. unfold W10R.vfmul_vf_list, W10R.vmap1, rv_vfmul_vf_list, vmap1. apply Forall2_vgen. intros j Hj.
  pose proof (lane_fmul (Znth j X 0) (bits32 s)) as H. rewrite of32_bits32 in H. exact H.
Qed.
Lemma xc_W10_vfdiv_vv_list : forall vl X Y,
  Forall2 nan_eqv (W10R.vfdiv_vv_list vl X Y) (rv_vfdiv_vv_list vl X Y).
Proof.
  intros. unfold W10R.vfdiv_vv_list, W10R.vmap2, rv_vfdiv_vv_list, vmap2. apply Forall2_vgen. intros j Hj.
  apply lane_fdiv.
Qed.

(* W10 is NOT equal to the library on NaN-producing inputs: concrete lanes (inf*0, inf+(-inf), inf-inf, 0/0).
   W10 gives 0x7f800001 = 2139095041 (FloatLib NaN), the library 0x7fc00000 = 2143289344 (hardware: logs/probe-nan-rvv.txt and
   logs/xcC-hw-w10-nan.txt, qemu-riscv64 7.2 and 11.1.3, VLEN 128/256/512). *)
Example xc_W10_nan_payload :
  W10R.vfmul_vv_list 1 [2139095040] [0] = [2139095041] /\ rv_vfmul_vv_list 1 [2139095040] [0] = [2143289344] /\
  W10R.vfadd_vv_list 1 [2139095040] [4286578688] = [2139095041] /\ rv_vfadd_vv_list 1 [2139095040] [4286578688] = [2143289344] /\
  W10R.vfdiv_vv_list 1 [0] [0] = [2139095041] /\ rv_vfdiv_vv_list 1 [0] [0] = [2143289344] /\
  W10R.vfadd_vf_list 1 [2139095040] (of32 4286578688) = [2139095041] /\ rv_vfadd_vf_list 1 [2139095040] 4286578688 = [2143289344] /\
  W10R.vfsub_vf_list 1 [2139095040] (of32 2139095040) = [2139095041] /\ rv_vfsub_vf_list 1 [2139095040] 2139095040 = [2143289344] /\
  W10R.vfrsub_vf_list 1 [2139095040] (of32 2139095040) = [2139095041] /\ rv_vfrsub_vf_list 1 [2139095040] 2139095040 = [2143289344] /\
  W10R.vfmul_vf_list 1 [2139095040] (of32 0) = [2139095041] /\ rv_vfmul_vf_list 1 [2139095040] 0 = [2143289344].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ------------------------------------------------------------------ list level: exact (inputs are cells) *)
Lemma xc_W10_vor_vx_list : forall vl X s, 0 <= vl -> 0 <= s < 4294967296 ->
  W10R.vor_vx_list vl X s = rv_vor_vx_u32_list vl X s.
Proof.
  intros vl X s Hv Hs. unfold W10R.vor_vx_list, W10R.vmap1, rv_vor_vx_u32_list, vmap1. apply (vgen_ext 0); [exact Hv|].
  intros j Hj. unfold W10L.rvv_vor_vx, rv_or32, u32. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma xc_W10_vsll_vx_list : forall vl X s, 0 <= vl ->
  W10R.vsll_vx_list vl X s = rv_vsll_vx_u32_list vl X s.
Proof.
  intros vl X s Hv. unfold W10R.vsll_vx_list, W10R.vmap1, rv_vsll_vx_u32_list, vmap1. apply (vgen_ext 0); [exact Hv|].
  intros j Hj. unfold W10L.rvv_vsll_vx, rv_sll32, u32, W10B.M32. reflexivity.
Qed.

Lemma xc_W10_vmflt_vf_list : forall vl X (s : fp32), 0 <= vl ->
  W10R.vmflt_vf_list vl X s = rv_vmflt_vf_list vl X (bits32 s).
Proof.
  intros vl X s Hv. unfold W10R.vmflt_vf_list, W10R.vmap1, rv_vmflt_vf_list, vmap1. apply (vgen_ext 0); [exact Hv|].
  intros j Hj. unfold W10L.rvv_vmflt_vf, rv_flt, fp32_compare. rewrite of32_bits32. unfold W10B.of32, of32. destruct (Binary.Bcompare 24 128 (fp32_of_bits (Znth j X 0)) s) as [[| |]|]; reflexivity.
Qed.

Lemma s32_id : forall a, -2147483648 <= a < 2147483648 -> s32 a = a.
Proof.
  intros a H. unfold s32.
  destruct (Z_lt_ge_dec a 0).
  - replace (a mod 4294967296) with (a + 4294967296) by (apply Z.mod_unique_pos with (q := -1); lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. lia.
  - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.
Lemma s32_W10 : forall z, cell z -> W10B.s32 z = s32 z.
Proof.
  intros z H. unfold cell in H. unfold W10B.s32, s32, W10B.M32. rewrite Z.mod_small by lia.
  destruct (Z_lt_dec z 2147483648).
  - rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.

Lemma xc_W10_vmslt_vx_list : forall vl X s, 0 <= vl -> -2147483648 <= s < 2147483648 ->
  (forall j, 0 <= j < vl -> cell (Znth j X 0)) ->
  W10R.vmslt_vx_list vl X s = rv_vmslt_vx_list vl X s.
Proof.
  intros vl X s Hv Hs Hc. unfold W10R.vmslt_vx_list, W10R.vmap1, rv_vmslt_vx_list, vmap1. apply (vgen_ext 0); [exact Hv|].
  intros j Hj. unfold W10L.rvv_vmslt_vx, rv_slt32. rewrite s32_W10 by (apply Hc; exact Hj). rewrite (s32_id s) by lia. reflexivity.
Qed.

Lemma xc_W10_vfmerge_vfm_list : forall vl X (s : fp32) M, 0 <= vl ->
  (forall j, 0 <= j < vl -> cell (Znth j X 0)) ->
  W10R.vfmerge_vfm_list vl X s M = rv_vfmerge_vfm_list vl X (bits32 s) M.
Proof.
  intros vl X s M Hv Hc. unfold W10R.vfmerge_vfm_list, W10R.vmap2, rv_vfmerge_vfm_list, vmap2. apply (vgen_ext 0); [exact Hv|].
  intros j Hj. specialize (Hc j Hj). unfold W10L.rvv_vfmerge_vfm.
  destruct (Znth j M 0 =? 0); simpl; [apply bits_of32_cell; exact Hc | reflexivity].
Qed.

Lemma xc_W10_vmerge_vvm_list : forall vl X Y M, 0 <= vl ->
  (forall j, 0 <= j < vl -> cell (Znth j X 0) /\ cell (Znth j Y 0)) ->
  W10R.vmerge_vvm_list vl X Y M = rv_vmerge_vvm_list vl X Y M.
Proof.
  intros vl X Y M Hv Hc. unfold W10R.vmerge_vvm_list, W10R.vmap3, rv_vmerge_vvm_list, vmap3. apply (vgen_ext 0); [exact Hv|].
  intros j Hj. destruct (Hc j Hj) as [H1 H2]. unfold W10L.rvv_vmerge_vvm.
  destruct (Znth j M 0 =? 0); simpl; apply bits_of32_cell; assumption.
Qed.

Lemma xc_W10_vreinterpret_f32_u32_list : forall X, Forall cell X -> W10R.vreinterpret_f32_u32_list X = rv_vreinterpret X.
Proof.
  intros X H. unfold W10R.vreinterpret_f32_u32_list, rv_vreinterpret, W10L.rvv_reinterpret_f32_u32.
  rewrite <- (map_id X) at 2. apply map_ext_in. intros a Ha. rewrite Forall_forall in H. apply bits_of32_cell. apply H. exact Ha.
Qed.
Lemma xc_W10_vreinterpret_u32_f32_list : forall X, Forall cell X -> W10R.vreinterpret_u32_f32_list X = rv_vreinterpret X.
Proof.
  intros X H. unfold W10R.vreinterpret_u32_f32_list, rv_vreinterpret, W10L.rvv_reinterpret_u32_f32.
  rewrite <- (map_id X) at 2. apply map_ext_in. intros a Ha. rewrite Forall_forall in H. apply bits_of32_cell. apply H. exact Ha.
Qed.
(* W10 treats i32 lanes as the same unsigned bit pattern (signed ops apply s32 in the consumer): identical to the library cells *)
Lemma xc_W10_vreinterpret_f32_i32_list : forall X, Forall cell X -> W10R.vreinterpret_f32_i32_list X = rv_vreinterpret X.
Proof.
  intros X H. unfold W10R.vreinterpret_f32_i32_list, rv_vreinterpret, W10L.rvv_reinterpret_f32_i32.
  rewrite <- (map_id X) at 2. apply map_ext_in. intros a Ha. rewrite Forall_forall in H. apply bits_of32_cell. apply H. exact Ha.
Qed.

(* memory *)
Lemma xc_W10_vle32_list : forall vl L, W10R.vle32_list vl L = rv_vle_f32_list vl L.
Proof. intros. reflexivity. Qed.
Lemma xc_W10_vse32_list : forall vl V, W10R.vse32_list vl V = rv_vse_f32_list vl V.
Proof. intros. reflexivity. Qed.

Lemma xc_W10_vsetvl_rel : forall N avl vl, SigLanes.Vsetvl.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.
Proof. intros. unfold SigLanes.Vsetvl.vsetvl_rel, vsetvl_rel. tauto. Qed.
