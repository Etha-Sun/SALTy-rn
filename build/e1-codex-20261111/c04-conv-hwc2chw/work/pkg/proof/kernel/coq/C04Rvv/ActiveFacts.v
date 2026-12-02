(* Active lanes of the pinned tail-agnostic RVV functions. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require NeonLib.NeonLib NeonLib.NeonLibFacts.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Definition active_eq n (X:list Z) (f:Z->Z) := forall j,0<=j<n ->Znth j X 0=f j.
Lemma active_tail : forall n f T,active_eq n (vgen n f++T) f.
Proof.
 intros n f T j HJ;change(Znth j(NeonLib.NeonLib.ngen n f++T) 0=f j).
 rewrite NeonLib.NeonLibFacts.Znth_app_l by (rewrite NeonLib.NeonLib.Zlength_ngen by lia;lia).
 apply NeonLib.NeonLib.Znth_ngen;assumption.
Qed.
Lemma active_fma : forall n A B s T a b,
 active_eq n A a ->active_eq n B b ->
 active_eq n (rv_vfmacc_vf_list n A B s++T) (fun j=>rv_ffma s (b j) (a j)).
Proof.
 intros n A B s T a b HA HB j HJ;unfold rv_vfmacc_vf_list,vmap2.
 rewrite (active_tail n _ T j HJ),HA,HB by assumption;reflexivity.
Qed.
Lemma active_move : forall n s T,active_eq n(rv_vfmv_v_f_list n s++T)(fun _=>s).
Proof. intros;apply active_tail. Qed.
Lemma active_vid : forall n T,active_eq n(rv_vid_list n++T)u32.
Proof. intros;apply active_tail. Qed.
Lemma active_add : forall n A s T a,active_eq n A a ->
 active_eq n(rv_vadd_vx_i32_list n A s++T)(fun j=>rv_add32 (a j) s).
Proof. intros n A s T a HA j HJ;unfold rv_vadd_vx_i32_list,vmap1;rewrite(active_tail n _ T j HJ),HA by assumption;reflexivity. Qed.
Lemma active_max : forall n A s T a,active_eq n A a ->
 active_eq n(rv_vfmax_vf_list n A s++T)(fun j=>rv_fmax (a j) s).
Proof. intros n A s T a HA j HJ;unfold rv_vfmax_vf_list,vmap1;rewrite(active_tail n _ T j HJ),HA by assumption;reflexivity. Qed.
Lemma active_min : forall n A s T a,active_eq n A a ->
 active_eq n(rv_vfmin_vf_list n A s++T)(fun j=>rv_fmin (a j) s).
Proof. intros n A s T a HA j HJ;unfold rv_vfmin_vf_list,vmap1;rewrite(active_tail n _ T j HJ),HA by assumption;reflexivity. Qed.
Lemma active_merge : forall n A B M T a b m,
 active_eq n A a ->active_eq n B b ->active_eq n M m ->
 active_eq n(rv_vmerge_vvm_list n A B M++T)(fun j=>if m j=?0 then a j else b j).
Proof.
 intros n A B M T a b m HA HB HM j HJ;unfold rv_vmerge_vvm_list,vmap3.
 rewrite(active_tail n _ T j HJ),HA,HB,HM by assumption;reflexivity.
Qed.
Lemma active_slide_down : forall n A s T a,active_eq n A a ->
 active_eq n(rv_vfslide1down_vf_list n A s++T)(fun j=>if j=?n-1 then s else a(j+1)).
Proof.
 intros n A s T a HA j HJ;unfold rv_vfslide1down_vf_list.
 rewrite(active_tail n _ T j HJ);destruct(Z.eqb_spec j(n-1));[reflexivity|rewrite HA by lia;reflexivity].
Qed.
Print Assumptions active_tail.
Print Assumptions active_fma.
Print Assumptions active_move.
Print Assumptions active_vid.
Print Assumptions active_add.
Print Assumptions active_max.
Print Assumptions active_min.
Print Assumptions active_merge.
Print Assumptions active_slide_down.
