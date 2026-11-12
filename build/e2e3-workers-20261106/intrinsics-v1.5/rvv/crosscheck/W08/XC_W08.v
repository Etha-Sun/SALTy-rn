(* Cross-check W08 (f32-ibilinear, RVV side) <-> unified library lib/rvv/RvvModel.v.
   Package (verbatim copies under pkg/): IbSpec.IbSpec (fz, lanes, ib_write) and IbShim.RvvLanes (vsetvl_rel, f32_of_lane, lane_of_f32,
   vle_lanes, vsub_lanes, vadd_lanes, vmulf_lanes, vse_vals).
   Memory shape: the package passes the WHOLE input array F (base b) and an element offset k, the result lists are
   vle_lanes vl k F = lanes vl (fun i => bits (F[k+i]));  the library (ruling 2) takes the same base + offset and applies
   rv_vle_f32_list vl (sublist k n L); xc_W08_vle_lanes proves they agree.  Stores: the package keeps the whole output array
   (OutFloatArray::full(b, tot, ib_write(L, s, vse_vals vl A))), the library stores exactly vl lanes (undef_full(p+s, vl) -> full)
   and frames the rest; xc_W08_ib_write_nth states the correspondence lane by lane.
   Arithmetic: vsub_lanes/vadd_lanes/vmulf_lanes use QCP FloatLib fp32_sub/add/mul: equal to the library up to the NaN payload
   (0x7f800001 instead of the hardware's 0x7fc00000): xc_W08_*_nan_eqv, with concrete counterexamples. *)
From Coq Require Import ZArith Bool Lia List.
From AUXLib Require Import ListLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary.
From SimpleC.SL Require Import FloatLib.
Require IbSpec.IbSpec IbShim.RvvLanes.
From VektoRvv Require Import RvvModel RvvNan.
Require Import XCB_Common.
Import ListNotations.
Local Open Scope Z_scope.

Module IS := IbSpec.IbSpec.
Module IL := IbShim.RvvLanes.

(* ------------------------------------------------------------------ generic list helpers *)
Lemma xc_W08_Znth_app1 : forall {A} (l1 l2 : list A) i d, 0 <= i < Zlength l1 -> Znth i (l1 ++ l2) d = Znth i l1 d.
Proof. intros A l1 l2 i d H. unfold Znth. apply app_nth1. rewrite Zlength_correct in H. lia. Qed.
Lemma xc_W08_Znth_app2 : forall {A} (l1 l2 : list A) i d, Zlength l1 <= i -> Znth i (l1 ++ l2) d = Znth (i - Zlength l1) l2 d.
Proof.
  intros A l1 l2 i d H. unfold Znth. rewrite app_nth2.
  - f_equal. rewrite Zlength_correct. lia.
  - rewrite Zlength_correct in H. lia.
Qed.
Lemma xc_W08_Znth_sublist : forall {A} (l : list A) lo hi i d, 0 <= lo -> 0 <= i -> i < hi - lo ->
  Znth i (sublist lo hi l) d = Znth (i + lo) l d.
Proof.
  intros A l lo hi i d Hlo Hi Hlt. unfold Znth, sublist.
  rewrite List.nth_skipn, List.nth_firstn.
  assert (Hb : (Z.to_nat lo + Z.to_nat i <? Z.to_nat hi)%nat = true) by (apply Nat.ltb_lt; lia).
  rewrite Hb. f_equal. lia.
Qed.
Lemma xc_W08_Zlength_sublist : forall {A} (l : list A) lo hi, 0 <= lo <= hi -> hi <= Zlength l -> Zlength (sublist lo hi l) = hi - lo.
Proof.
  intros A l lo hi [H1 H2] H3. unfold sublist. rewrite Zlength_correct, length_skipn, length_firstn.
  rewrite Zlength_correct in H3. lia.
Qed.

Lemma xc_W08_lanes_n_map : forall {A} (f : Z -> A) n i, IS.lanes_n f i n = map f (Zseq i n).
Proof. intros A f. induction n as [|n IH]; intros i; simpl; [reflexivity|]. f_equal. apply IH. Qed.
Lemma xc_W08_lanes_vgen : forall {A} (f : Z -> A) vl, IS.lanes vl f = vgen vl f.
Proof. intros. unfold IS.lanes, vgen. apply xc_W08_lanes_n_map. Qed.

(* ------------------------------------------------------------------ vsetvl *)
Lemma xc_W08_vsetvl_rel : forall N avl vl, IL.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.
Proof. intros. split; intro H; exact H. Qed.
Lemma xc_W08_vsetvl_of_vsl : forall N vf a, vsl_ok N vf -> 0 < a -> IL.vsetvl_rel N a (vsl_app vf a).
Proof. intros N vf a H Ha. exact (vsetvl_rel_of_vsl N vf a H Ha). Qed.

(* ------------------------------------------------------------------ bit-pattern conversions *)
Lemma xc_W08_f32_of_lane : forall z, IL.f32_of_lane z = of32 z. Proof. reflexivity. Qed.
Lemma xc_W08_lane_of_f32 : forall x, IL.lane_of_f32 x = bits32 x. Proof. reflexivity. Qed.

(* default-independence of Znth inside the range *)
Lemma xc_W08_Znth_indep : forall {A} (l : list A) i d1 d2, 0 <= i < Zlength l -> Znth i l d1 = Znth i l d2.
Proof. intros A l i d1 d2 H. unfold Znth. apply nth_indep. rewrite Zlength_correct in H. lia. Qed.

(* ------------------------------------------------------------------ vle: base + offset *)
Lemma xc_W08_vle_lanes : forall vl k F, 0 <= vl -> 0 <= k -> k + vl <= Zlength F ->
  IL.vle_lanes vl k F = rv_vle_f32_list vl (sublist k (Zlength F) F).
Proof.
  intros vl k F Hvl Hk Hr. unfold IL.vle_lanes, rv_vle_f32_list. rewrite xc_W08_lanes_vgen.
  unfold vgen. apply map_ext_in. intros j Hj.
  apply xc_in_Zseq in Hj. rewrite Z2Nat.id in Hj by lia. simpl in Hj.
  rewrite (xc_W08_Znth_sublist F k (Zlength F) j (of32 0)) by lia.
  rewrite (xc_W08_Znth_indep F (k + j) IS.fz (of32 0)) by lia.
  unfold IL.lane_of_f32, bits32. rewrite Z.add_comm. reflexivity.
Qed.

(* ------------------------------------------------------------------ vse *)
Lemma xc_W08_vse_vals : forall vl A, 0 <= vl -> IL.vse_vals vl A = rv_vse_f32_list vl A.
Proof. intros. unfold IL.vse_vals, rv_vse_f32_list. rewrite xc_W08_lanes_vgen. reflexivity. Qed.

(* the package's whole-array result ib_write L s X, lane by lane: lanes [s, s+|X|) are X, every other lane is unchanged
   (the library: full(p+s, |X|, X) with the rest of the array framed unchanged) *)
Lemma xc_W08_ib_write_nth : forall (L X : list fp32) s i d, 0 <= s -> s + Zlength X <= Zlength L -> 0 <= i < Zlength L ->
  Znth i (IS.ib_write L s X) d = if i <? s then Znth i L d else if i <? s + Zlength X then Znth (i - s) X d else Znth i L d.
Proof.
  intros L X s i d Hs Hx Hi. unfold IS.ib_write.
  pose proof (Zlength_nonneg X) as HX.
  assert (LA : Zlength (sublist 0 s L) = s) by (rewrite xc_W08_Zlength_sublist; lia).
  assert (LB : Zlength (sublist (s + Zlength X) (Zlength L) L) = Zlength L - (s + Zlength X))
    by (apply xc_W08_Zlength_sublist; lia).
  destruct (i <? s) eqn:E1.
  - apply Z.ltb_lt in E1. rewrite xc_W08_Znth_app1 by (rewrite LA; lia).
    rewrite xc_W08_Znth_sublist by lia. f_equal; lia.
  - apply Z.ltb_ge in E1. rewrite xc_W08_Znth_app2 by lia. rewrite LA.
    destruct (i <? s + Zlength X) eqn:E2.
    + apply Z.ltb_lt in E2. rewrite xc_W08_Znth_app1 by lia. reflexivity.
    + apply Z.ltb_ge in E2. rewrite xc_W08_Znth_app2 by lia.
      rewrite xc_W08_Znth_sublist by lia. f_equal. lia.
Qed.
Lemma xc_W08_ib_write_Zlength : forall (L X : list fp32) s, 0 <= s -> s + Zlength X <= Zlength L ->
  Zlength (IS.ib_write L s X) = Zlength L.
Proof.
  intros L X s Hs Hx. unfold IS.ib_write. pose proof (Zlength_nonneg X). rewrite !Zlength_app.
  rewrite !xc_W08_Zlength_sublist by lia. lia.
Qed.

(* ------------------------------------------------------------------ arithmetic: equal up to the NaN payload *)
Lemma xc_W08_vsub_lanes_nan_eqv : forall vl A B, (forall j, 0 <= j < vl -> 0 <= Znth j A 0 < 4294967296) ->
  (forall j, 0 <= j < vl -> 0 <= Znth j B 0 < 4294967296) ->
  forall j, 0 <= j < vl -> nan_eqv (Znth j (IL.vsub_lanes vl A B) 0) (Znth j (rv_vfsub_vv_list vl A B) 0).
Proof.
  intros vl A B HA HB j Hj. unfold IL.vsub_lanes, rv_vfsub_vv_list, vmap2. rewrite xc_W08_lanes_vgen. rewrite !Znth_vgen by lia.
  unfold IL.lane_of_f32, IL.f32_of_lane.
  pose proof (fp32_sub_nan_eqv (of32 (Znth j A 0)) (of32 (Znth j B 0))) as H.
  rewrite bits32_of32 in H by (apply HA; lia). rewrite bits32_of32 in H by (apply HB; lia). exact H.
Qed.
Lemma xc_W08_vadd_lanes_nan_eqv : forall vl A B, (forall j, 0 <= j < vl -> 0 <= Znth j A 0 < 4294967296) ->
  (forall j, 0 <= j < vl -> 0 <= Znth j B 0 < 4294967296) ->
  forall j, 0 <= j < vl -> nan_eqv (Znth j (IL.vadd_lanes vl A B) 0) (Znth j (rv_vfadd_vv_list vl A B) 0).
Proof.
  intros vl A B HA HB j Hj. unfold IL.vadd_lanes, rv_vfadd_vv_list, vmap2. rewrite xc_W08_lanes_vgen. rewrite !Znth_vgen by lia.
  unfold IL.lane_of_f32, IL.f32_of_lane.
  pose proof (fp32_add_nan_eqv (of32 (Znth j A 0)) (of32 (Znth j B 0))) as H.
  rewrite bits32_of32 in H by (apply HA; lia). rewrite bits32_of32 in H by (apply HB; lia). exact H.
Qed.
Lemma xc_W08_vmulf_lanes_nan_eqv : forall vl A s, (forall j, 0 <= j < vl -> 0 <= Znth j A 0 < 4294967296) ->
  forall j, 0 <= j < vl -> nan_eqv (Znth j (IL.vmulf_lanes vl A s) 0) (Znth j (rv_vfmul_vf_list vl A (bits32 s)) 0).
Proof.
  intros vl A s HA j Hj. unfold IL.vmulf_lanes, rv_vfmul_vf_list, vmap1. rewrite xc_W08_lanes_vgen. rewrite !Znth_vgen by lia.
  unfold IL.lane_of_f32, IL.f32_of_lane.
  pose proof (fp32_mul_nan_eqv (of32 (Znth j A 0)) s) as H. rewrite bits32_of32 in H by (apply HA; lia). exact H.
Qed.

(* where they are NOT equal: a NaN result.  inf * 0: package 0x7f800001, library (= qemu-riscv64 7.2 / 11.1.3, VLEN 128/256/512,
   logs/probe-nan-rvv.txt: vfmul 7f800000 * 00000000 = 7fc00000) 0x7fc00000 *)
Example xc_W08_vmulf_counterexample :
  IL.vmulf_lanes 1 [2139095040] (of32 0) = [2139095041] /\ rv_vfmul_vf_list 1 [2139095040] 0 = [2143289344].
Proof. split; vm_compute; reflexivity. Qed.
Example xc_W08_vsub_counterexample : (* inf - inf *)
  IL.vsub_lanes 1 [2139095040] [2139095040] = [2139095041] /\ rv_vfsub_vv_list 1 [2139095040] [2139095040] = [2143289344].
Proof. split; vm_compute; reflexivity. Qed.
Example xc_W08_vadd_counterexample : (* inf + (-inf) *)
  IL.vadd_lanes 1 [2139095040] [4286578688] = [2139095041] /\ rv_vfadd_vv_list 1 [2139095040] [4286578688] = [2143289344].
Proof. split; vm_compute; reflexivity. Qed.
