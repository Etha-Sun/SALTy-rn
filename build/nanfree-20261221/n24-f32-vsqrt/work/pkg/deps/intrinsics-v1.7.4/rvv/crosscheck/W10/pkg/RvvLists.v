(* List-level (whole-register) functions used by the RVV intrinsic contracts of the QCP model.
   A vector register is a list of N 32-bit lane patterns (Z in [0,2^32)); float lanes are carried as bit
   patterns, masks as 0/1.  Each *_list function applies one named per-lane function of RvvLanes.v to the
   active lanes 0..vl-1 (lanes >= vl are tail-agnostic and appear in the contracts as a fresh list T).
   Faithfulness of the per-lane functions to the real instruction: difftest (DiffCheck.v ok_<op>). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From SigLanes Require Import LaneBase RvvLanes.
Import ListNotations.
Local Open Scope Z_scope.

Definition vgen {A : Type} (vl : Z) (g : Z -> A) : list A := map g (Zseq 0 (Z.to_nat vl)).
Definition vmap1 (f : Z -> Z) (vl : Z) (X : list Z) : list Z := vgen vl (fun j => f (Znth j X 0)).
Definition vmap2 (f : Z -> Z -> Z) (vl : Z) (X Y : list Z) : list Z :=
  vgen vl (fun j => f (Znth j X 0) (Znth j Y 0)).
Definition vmap3 (f : Z -> Z -> Z -> Z) (vl : Z) (X Y M : list Z) : list Z :=
  vgen vl (fun j => f (Znth j X 0) (Znth j Y 0) (Znth j M 0)).

Definition b2z (b : bool) : Z := if b then 1 else 0.

(* memory -> register: lane j = bit pattern of the j-th float *)
Definition vle32_list (vl : Z) (L : list fp32) : list Z := vgen vl (fun j => bits32 (Znth j L (of32 0))).

Definition vfadd_vv_list (vl : Z) (X Y : list Z) : list Z :=
  vmap2 (fun a b => bits32 (rvv_vfadd_vv (of32 a) (of32 b))) vl X Y.
Definition vfadd_vf_list (vl : Z) (X : list Z) (s : fp32) : list Z :=
  vmap1 (fun a => bits32 (rvv_vfadd_vf (of32 a) s)) vl X.
Definition vfsub_vf_list (vl : Z) (X : list Z) (s : fp32) : list Z :=
  vmap1 (fun a => bits32 (rvv_vfsub_vf (of32 a) s)) vl X.
Definition vfrsub_vf_list (vl : Z) (X : list Z) (s : fp32) : list Z :=
  vmap1 (fun a => bits32 (rvv_vfrsub_vf (of32 a) s)) vl X.
Definition vfmul_vv_list (vl : Z) (X Y : list Z) : list Z :=
  vmap2 (fun a b => bits32 (rvv_vfmul_vv (of32 a) (of32 b))) vl X Y.
Definition vfmul_vf_list (vl : Z) (X : list Z) (s : fp32) : list Z :=
  vmap1 (fun a => bits32 (rvv_vfmul_vf (of32 a) s)) vl X.
Definition vfdiv_vv_list (vl : Z) (X Y : list Z) : list Z :=
  vmap2 (fun a b => bits32 (rvv_vfdiv_vv (of32 a) (of32 b))) vl X Y.

Definition vor_vx_list (vl : Z) (X : list Z) (s : Z) : list Z := vmap1 (fun a => rvv_vor_vx a s) vl X.
Definition vsll_vx_list (vl : Z) (X : list Z) (s : Z) : list Z := vmap1 (fun a => rvv_vsll_vx a s) vl X.

Definition vmflt_vf_list (vl : Z) (X : list Z) (s : fp32) : list Z :=
  vmap1 (fun a => b2z (rvv_vmflt_vf (of32 a) s)) vl X.
Definition vmslt_vx_list (vl : Z) (X : list Z) (s : Z) : list Z :=
  vmap1 (fun a => b2z (rvv_vmslt_vx a s)) vl X.

(* vfmerge.vfm(op, scalar, mask): scalar where the mask lane is set, else op lane *)
Definition vfmerge_vfm_list (vl : Z) (X : list Z) (s : fp32) (M : list Z) : list Z :=
  vmap2 (fun a m => bits32 (rvv_vfmerge_vfm (of32 a) s (negb (Z.eqb m 0)))) vl X M.
(* vmerge.vvm(op1, op2, mask): op2 lane where the mask lane is set, else op1 lane *)
Definition vmerge_vvm_list (vl : Z) (X Y M : list Z) : list Z :=
  vmap3 (fun a b m => bits32 (rvv_vmerge_vvm (of32 a) (of32 b) (negb (Z.eqb m 0)))) vl X Y M.

(* register -> memory: lane j < vl as a float *)
Definition vse32_list (vl : Z) (V : list Z) : list fp32 := vgen vl (fun j => of32 (Znth j V 0)).

(* vreinterpret: all lanes (no vl, no tail) *)
Definition vreinterpret_f32_u32_list (X : list Z) : list Z := map (fun a => rvv_reinterpret_f32_u32 (of32 a)) X.
Definition vreinterpret_u32_f32_list (X : list Z) : list Z := map (fun a => bits32 (rvv_reinterpret_u32_f32 a)) X.
Definition vreinterpret_f32_i32_list (X : list Z) : list Z := map (fun a => rvv_reinterpret_f32_i32 (of32 a)) X.

(* ---- generic list facts ---- *)
Lemma Zlength_vgen : forall {A : Type} vl (g : Z -> A), 0 <= vl -> Zlength (vgen vl g) = vl.
Proof.
  intros A vl g H. unfold vgen. rewrite Zlength_correct, length_map, Zseq_length. lia.
Qed.

Lemma Znth_vgen : forall {A : Type} vl (g : Z -> A) j d, 0 <= j < vl -> Znth j (vgen vl g) d = g j.
Proof.
  intros A vl g j d H. unfold vgen, Znth.
  assert (Hl : (Z.to_nat j < length (map g (Zseq 0 (Z.to_nat vl))))%nat)
    by (rewrite length_map, Zseq_length; lia).
  rewrite (nth_indep _ d (g 0) Hl).
  rewrite (map_nth g (Zseq 0 (Z.to_nat vl)) 0 (Z.to_nat j)).
  rewrite Zseq_nth by lia. f_equal. lia.
Qed.
