(* VmcStepX: x86 lane lemmas for the verification conditions (register lists, stores, the mul/add/max/min chain). *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From X86Lib Require Import X86Base X86Lib.
Import ListNotations.
Local Open Scope Z_scope.
Require Import Vmc.VmcSpec Vmc.VmcX86 Vmc.VmcLane Vmc.VmcLists.

Lemma agen_ext_in : forall {A : Type} n (f g : Z -> A), (forall j, 0 <= j < n -> f j = g j) -> agen n f = agen n g.
Proof. intros A n f g H. unfold agen. apply map_ext_in. intros j Hj. apply In_Zseq0 in Hj. apply H. lia. Qed.

Lemma vx_vec_lane : forall X W lo hi isf r j0 j, 0 <= j < 4 ->
  Znth j (vx_vec X W lo hi isf r j0) 0 = vx_lane_bits X W lo hi isf r (j0 + j).
Proof. intros. unfold vx_vec. rewrite Znth_agen by lia. reflexivity. Qed.

Lemma x86_store_len : forall V n, 0 <= n -> Zlength (x86_store_ps V n) = n.
Proof. intros. unfold x86_store_ps. apply Zlength_agen. lia. Qed.

Lemma x86_store_lane : forall V n u, 0 <= u < n -> Znth u (x86_store_ps V n) fz = of32 (Znth u V 0).
Proof. intros V n u H. unfold x86_store_ps. rewrite Znth_agen by lia. reflexivity. Qed.

(* storing w <= 4 lanes of a row's register: the stored cells are the row's values *)
Lemma x86_store_vx : forall X W lo hi isf r jd w u, 0 <= u < w -> w <= 4 ->
  Znth u (x86_store_ps (vx_vec X W lo hi isf r jd) w) fz = vx_val X W lo hi isf r (jd + u).
Proof.
  intros X W lo hi isf r jd w u Hu Hw.
  rewrite x86_store_lane by lia. rewrite vx_vec_lane by lia.
  unfold vx_val. reflexivity.
Qed.

(* after movehl (hi lanes moved down) the first lanes are lanes 2, 3 of the register *)
Lemma movehl_lane : forall V j, 0 <= j < 2 -> Znth j (x86_mm_movehl_ps V V) 0 = Znth (j + 2) V 0.
Proof.
  intros V j H. unfold x86_mm_movehl_ps. rewrite Znth_agen by lia.
  destruct (j <? 2) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
Qed.

Lemma loadu_lane : forall L i j, 0 <= j < 4 -> Znth j (x86_loadu_ps4 L i) 0 = bits_of_fp32 (Znth (i + j) L (of32 0)).
Proof. intros. unfold x86_loadu_ps4. rewrite Znth_agen by lia. reflexivity. Qed.

Lemma set1_lane : forall v j, 0 <= j < 4 -> Znth j (x86_mm_set1_ps v) 0 = bits_of_fp32 v.
Proof. intros. unfold x86_mm_set1_ps. rewrite Znth_agen by lia. reflexivity. Qed.

(* the register chain mul, add (relational contracts), max, min equals the lane list of the reference *)
Lemma vx_vec_comp : forall X W lo hi isf r jd sx sw sb R R',
  R_mm_mul_ps (x86_loadu_ps4 X sx) (x86_loadu_ps4 W sw) R ->
  R_mm_add_ps R (x86_loadu_ps4 W sb) R' ->
  X86Base.isnan32 (bits_of_fp32 lo) = false ->
  0 <= jd -> jd mod 4 = 0 -> sx = r * isf + jd -> sw = 2 * jd -> sb = 2 * jd + 4 ->
  0 <= sx -> sx + 4 <= Zlength X -> sw + 4 <= Zlength W -> sb + 4 <= Zlength W ->
  x86_mm_min_ps (x86_mm_max_ps R' (x86_mm_set1_ps lo)) (x86_mm_set1_ps hi) = vx_vec X W lo hi isf r jd.
Proof.
  intros X W lo hi isf r jd sx sw sb R R' HM HA Nlo Hjd Hj4 Hsx Hsw Hsb Hsx0 Hx Hw Hb.
  destruct HM as [HMl HM]. destruct HA as [HAl HA].
  unfold x86_mm_min_ps, x86_mm_max_ps, lw2, vx_vec. apply agen_ext_in. intros j Hj.
  rewrite Znth_agen by lia. rewrite !set1_lane by lia.
  assert (Hm := HM j Hj). assert (Ha := HA j Hj).
  repeat (rewrite loadu_lane in Hm by lia). repeat (rewrite loadu_lane in Ha by lia).
  unfold vx_lane_bits, vx_lane.
  assert (Hr : forall f, 0 <= bits_of_fp32 f < 4294967296) by (intro f; exact (bits32_range f)).
  assert (E1 : sx + j = r * isf + (jd + j)) by lia.
  assert (E2 : sw + j = 8 * ((jd + j) / 4) + (jd + j) mod 4).
  { clear - Hj Hj4 Hjd Hsw. subst sw. Z.div_mod_to_equations. lia. }
  assert (E3 : sb + j = 8 * ((jd + j) / 4) + 4 + (jd + j) mod 4).
  { clear - Hj Hj4 Hjd Hsb. subst sb. Z.div_mod_to_equations. lia. }
  rewrite E1 in Hm. rewrite E2 in Hm. rewrite E3 in Ha.
  rewrite (Znth_indep X (r * isf + (jd + j)) (of32 0) fz) in Hm by lia.
  rewrite (Znth_indep W (8 * ((jd + j) / 4) + (jd + j) mod 4) (of32 0) fz) in Hm by (clear - Hj Hj4 Hjd Hw Hsw; subst sw; Z.div_mod_to_equations; lia).
  rewrite (Znth_indep W (8 * ((jd + j) / 4) + 4 + (jd + j) mod 4) (of32 0) fz) in Ha by (clear - Hj Hj4 Hjd Hb Hsb; subst sb; Z.div_mod_to_equations; lia).
  apply (x86_final_exact _ _ _ (bits_of_fp32 lo) (bits_of_fp32 hi) _ _ (Hr _) (Hr _) (Hr _) (Hr _) (Hr _) Nlo Hm Ha).
Qed.

(* the solver of the x86 verification conditions: as vsolve3, with the x86 state statement vx_st *)
Require Import Vmc.VmcTac Vmc.VmcMem.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac vxstinit := dump_pre_spatial; unfold vx_st, vx_mem2; apply eq_sym; apply g_mem_init_pos; lia.
Ltac vsolve3x R I O :=
  vsplit;
  lazymatch goal with
  | |- _ |-- “ _ ” =>
      first [ solve [dump_pre_spatial; assumption] | solve [vst] | solve [vxstinit]
            | solve [dump_pre_spatial; unfold vx_st; reflexivity] | solve [dump_pre_spatial; unfold vm_st; reflexivity]
            | solve [dump_pre_spatial; apply Z.rem_mul; lia] | solve [vpure6 R I O] ]
  | _ =>
      first [ solve [cancel; vcs; cancel] | solve [vfu; cancel; vcs; cancel]
            | solve [cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]]
            | solve [vfu; cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]] ]
  end.

(* the bit tests on the remaining byte count c = 4 * m of the tail (m channels, 1 <= m <= 3) *)
Lemma land8_pos : forall c m, c = 4 * m -> 1 <= m <= 3 -> Z.land c 8 <> 0 -> 2 <= m.
Proof. intros c m Hc Hm H. subst c. assert (m = 1 \/ m = 2 \/ m = 3) by lia. destruct H0 as [E|[E|E]]; subst m; vm_compute in H; first [lia | exfalso; apply H; reflexivity]. Qed.
Lemma land8_neg : forall c m, c = 4 * m -> 1 <= m <= 3 -> Z.land c 8 = 0 -> m = 1.
Proof. intros c m Hc Hm H. subst c. assert (m = 1 \/ m = 2 \/ m = 3) by lia. destruct H0 as [E|[E|E]]; subst m; vm_compute in H; first [lia | discriminate H]. Qed.
Lemma land4_pos : forall c m, c = 4 * m -> 1 <= m <= 3 -> Z.land c 4 <> 0 -> m = 1 \/ m = 3.
Proof. intros c m Hc Hm H. subst c. assert (m = 1 \/ m = 2 \/ m = 3) by lia. destruct H0 as [E|[E|E]]; subst m; vm_compute in H; first [lia | exfalso; apply H; reflexivity]. Qed.
Lemma land4_neg : forall c m, c = 4 * m -> 1 <= m <= 3 -> Z.land c 4 = 0 -> m = 2.
Proof. intros c m Hc Hm H. subst c. assert (m = 1 \/ m = 2 \/ m = 3) by lia. destruct H0 as [E|[E|E]]; subst m; vm_compute in H; first [lia | discriminate H]. Qed.

(* normalise the 64-bit address casts innermost first (each distinct term once; no retries of outer terms) *)
Ltac vuln1 tac :=
  repeat match goal with
  | |- context [unsigned_last_nbits ?x 64] =>
      lazymatch constr:(x) with context [unsigned_last_nbits _ _] => fail | _ => idtac end;
      let E := fresh "Uu" in
      assert (E : unsigned_last_nbits x 64 = x) by (apply unsigned_last_nbits_eq; vu64; split; tac);
      rewrite E
  end.

(* a single stored lane taken from a ghost register whose lane 0 is known *)
Lemma store1_ghost : forall X W lo hi isf r jd k (V : list Z),
  0 <= k < 4 -> Znth 0 V 0 = Znth k (vx_vec X W lo hi isf r jd) 0 ->
  Znth 0 (x86_store_ps V 1) fz = vx_val X W lo hi isf r (jd + k).
Proof.
  intros X W lo hi isf r jd k V Hk H.
  rewrite x86_store_lane by lia. rewrite H. rewrite vx_vec_lane by lia.
  unfold vx_val. reflexivity.
Qed.

(* debugging variant: report the unsolved goals instead of failing *)
Ltac vsolve3xd R I O :=
  vsplit;
  lazymatch goal with
  | |- _ |-- “ ?P ” =>
      first [ solve [dump_pre_spatial; assumption] | solve [vst] | solve [vxstinit]
            | solve [dump_pre_spatial; unfold vx_st; reflexivity] | solve [dump_pre_spatial; unfold vm_st; reflexivity]
            | solve [dump_pre_spatial; apply Z.rem_mul; lia] | solve [vpure6 R I O] | idtac "UNSOLVED" P ]
  | _ =>
      first [ solve [cancel; vcs; cancel] | solve [vfu; cancel; vcs; cancel]
            | solve [cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]]
            | solve [vfu; cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]] | idtac "UNSOLVED-SPATIAL" ]
  end.
