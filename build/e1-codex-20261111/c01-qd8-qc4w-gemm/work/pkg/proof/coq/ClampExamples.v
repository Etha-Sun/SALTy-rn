(* Concrete unified-model checks only; this is not a kernel VC proof. *)
From Coq Require Import ZArith List.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Open Scope Z_scope.

Definition fixed_clamp (x lo hi:Z) : Z :=
 let c := if Z.eqb (rv_fne x x) 0 then rv_fmin (rv_fmax x lo) hi else x in
 let c := if isnan32 lo then lo else c in
 if isnan32 hi then hi else c.

Lemma fixed_clamp_restore : forall x lo hi,
 isnan32 lo = false -> isnan32 hi = false -> rv_fne x x <> 0 ->
 fixed_clamp x lo hi = x.
Proof.
 intros x lo hi Hlo Hhi Hx. unfold fixed_clamp.
 rewrite Hhi,Hlo. apply Z.eqb_neq in Hx. rewrite Hx. reflexivity.
Qed.
Lemma fixed_clamp_numbers : forall x lo hi,
 isnan32 lo = false -> isnan32 hi = false -> rv_fne x x = 0 ->
 fixed_clamp x lo hi = rv_fmin (rv_fmax x lo) hi.
Proof. intros x lo hi Hlo Hhi Hx. unfold fixed_clamp. rewrite Hhi,Hlo,Hx. reflexivity. Qed.
Lemma fixed_clamp_upper_nan : forall x lo hi,
 isnan32 hi = true -> fixed_clamp x lo hi = hi.
Proof. intros x lo hi H. unfold fixed_clamp. rewrite H. reflexivity. Qed.

Lemma self_qnan : rv_fne 2143289344 2143289344 = 1.
Proof. vm_compute; reflexivity. Qed.
Lemma self_snan : rv_fne 2139169605 2139169605 = 1.
Proof. vm_compute; reflexivity. Qed.
Lemma original_clamp_drops_nan :
 rv_fmin (rv_fmax 2143289344 3212836864) 1065353216 = 3212836864.
Proof. vm_compute; reflexivity. Qed.
Lemma repaired_clamp_keeps_nan :
 fixed_clamp 2143289344 3212836864 1065353216 = 2143289344.
Proof. vm_compute; reflexivity. Qed.
Lemma repaired_nan_bounds :
 fixed_clamp 0 2143289344 1065353216 = 2143289344 /\
 fixed_clamp 0 3212836864 2143289344 = 2143289344.
Proof. vm_compute; split; reflexivity. Qed.
Lemma finite_inputs_generate_nan :
 rv_ffma (rv_fmul (rv_fcvt_f_x 127) 2139095039) 0 0 = 2143289344.
Proof. vm_compute; reflexivity. Qed.
Lemma repaired_finite_counterexample :
 fixed_clamp (rv_ffma (rv_fmul (rv_fcvt_f_x 127) 2139095039) 0 0)
             3212836864 1065353216 = 2143289344.
Proof. vm_compute; reflexivity. Qed.
Print Assumptions self_qnan.
Print Assumptions self_snan.
Print Assumptions original_clamp_drops_nan.
Print Assumptions repaired_clamp_keeps_nan.
Print Assumptions repaired_nan_bounds.
Print Assumptions finite_inputs_generate_nan.
Print Assumptions repaired_finite_counterexample.
Print Assumptions fixed_clamp_restore.
Print Assumptions fixed_clamp_numbers.
Print Assumptions fixed_clamp_upper_nan.
