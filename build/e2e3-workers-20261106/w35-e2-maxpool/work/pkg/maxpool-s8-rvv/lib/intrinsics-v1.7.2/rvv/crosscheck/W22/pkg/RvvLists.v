(* List-level (whole-register) functions of the RVV intrinsic contracts: each applies one named per-lane function
   of RvvLanes.v to the active lanes 0..vl-1 (lanes >= vl are tail-agnostic and appear in the contracts as a fresh T). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From CvtLanes Require Import LaneBase RvvLanes.
Import ListNotations.
Local Open Scope Z_scope.

Definition vgen {A : Type} (vl : Z) (g : Z -> A) : list A := map g (Zseq 0 (Z.to_nat vl)).
Definition vmap1 (f : Z -> Z) (vl : Z) (X : list Z) : list Z := vgen vl (fun j => f (Znth j X 0)).

Definition vle32_list (vl : Z) (L : list fp32) : list Z := vgen vl (fun j => bits32 (Znth j L (of32 0))).
Definition vfmul_vf_list (vl : Z) (X : list Z) (s : fp32) : list Z :=
  vmap1 (fun a => bits32 (rvv_vfmul_vf (of32 a) s)) vl X.
Definition vfmax_vf_list (vl : Z) (X : list Z) (s : fp32) : list Z :=
  vmap1 (fun a => bits32 (rvv_vfmax_vf (of32 a) s)) vl X.
Definition vfmin_vf_list (vl : Z) (X : list Z) (s : fp32) : list Z :=
  vmap1 (fun a => bits32 (rvv_vfmin_vf (of32 a) s)) vl X.
Definition vfcvt_x_f_list (vl : Z) (X : list Z) : list Z := vmap1 (fun a => rvv_vfcvt_x_f (of32 a)) vl X.
Definition vadd_vx_list (vl : Z) (X : list Z) (s : Z) : list Z := vmap1 (fun a => rvv_vadd_vx a s) vl X.
Definition vncvt16_list (vl : Z) (X : list Z) : list Z := vmap1 rvv_vncvt16 vl X.
Definition vncvt8_list (vl : Z) (X : list Z) : list Z := vmap1 rvv_vncvt8 vl X.
Definition vse8_list (vl : Z) (V : list Z) : list Z := vgen vl (fun j => rvv_vse8 (Znth j V 0)).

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
