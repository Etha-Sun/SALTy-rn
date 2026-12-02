From Coq Require Import ZArith List Lia Reals.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From C12 Require Import BlockModels KernelModel Literals.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
(* General list lemmas reused from W22 Chain.v, applied to unified v1.6 functions. *)
Lemma c12_Znth_app_vgen : forall {A:Type} vl (g:Z->A) (T:list A) j d,
  0<=j<vl -> Znth j (vgen vl g ++ T) d = g j.
Proof. intros. rewrite app_Znth1 by (rewrite Zlength_vgen;lia). apply Znth_vgen;lia. Qed.
Lemma c12_hd_vgen_one : forall (f:Z->Z), hd 0 (vgen 1 f) = f 0.
Proof. reflexivity. Qed.
Ltac c12_unfold_vectors :=
 unfold rv_vreinterpret, rv_vfabs_list, rv_vadd_vx_i32_list,
 rv_vand_vx_u32_list, rv_vmax_u32_list, rv_vfmul_vf_list,
 rv_vfmadd_vf_list, rv_vmfne_vv_list, rv_vmerge_vxm_list,
 rv_vnsrl_32_16_list, rv_vand_vx_u16_list, rv_vadd_vv_u16_list,
 rv_vor_vv_u16_list, rv_vse_u16_list, vmap1, vmap2;
 cbv beta zeta.
Ltac c12_lane_normalize :=
 repeat first [rewrite c12_hd_vgen_one | rewrite c12_Znth_app_vgen by lia |
               rewrite Znth_vgen by lia | rewrite Znth0_cons]; cbv beta zeta.
Lemma c12_block_pointwise : forall vl X j, 0<=j<vl ->
 Znth j (b_block vl X) 0 =
 hd 0 (b_block 1 [Znth j X 0]).
Proof.
 intros. unfold b_block. c12_unfold_vectors.
 repeat progress c12_lane_normalize.
 reflexivity.
Qed.
Lemma c12_literal_hi : bits32 (fp32_of_real (5192296858534827628530496329220096.0)%R) = 2004877312.
Proof. rewrite f16_scale_hi_decimal. vm_compute. reflexivity. Qed.
Lemma c12_literal_lo : bits32 (fp32_of_real (7.7037197775489434122239117703397092741524065928615527809597551822662353515625e-34)%R) = 142606336.
Proof. rewrite c12_scale_lo_scientific. vm_compute. reflexivity. Qed.
Print Assumptions c12_block_pointwise.
Print Assumptions c12_literal_hi.
Print Assumptions c12_literal_lo.
Lemma c12_Znth_map : forall {A B:Type} (f:A->B) L j (d:B) (d':A),
 0<=j<Zlength L -> Znth j (map f L) d = f (Znth j L d').
Proof.
 intros A B f L j d d' H. unfold Znth.
 assert (Hn:(Z.to_nat j < length L)%nat) by (rewrite Zlength_correct in H;lia).
 rewrite (nth_indep (map f L) d (f d')) by (rewrite length_map;assumption).
 rewrite map_nth. reflexivity.
Qed.
Lemma c12_loaded_lane : forall i vl F V j,
 c12_loaded i vl F V -> 0<=j<vl -> 0<=i-vl -> i<=Zlength F ->
 Znth j V 0 = bits32 (Znth (j+i-vl) F (of32 0)).
Proof.
 intros i vl F V j H Hj Hlo Hhi.
 unfold c12_loaded in H.
 pose proof (f_equal (fun L:list Z => Znth j L 0) H) as E.
 cbn beta in E.
 rewrite Znth_sublist0 in E by lia.
 unfold rv_vle_f32_list in E. rewrite Znth_vgen in E by lia.
 rewrite Znth_sublist in E by lia.
 replace (j+(i-vl)) with (j+i-vl) in E by ring. exact E.
Qed.
Print Assumptions c12_loaded_lane.
