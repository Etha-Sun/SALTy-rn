(* VmcObs: the observation relation between the final output memories of the x86 and the RVV kernel.
   Every written cell is related (numeric equality or both NaN), every padding cell is untouched on both sides. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From X86Lib Require Import X86Base.
Require Import Vmc.VmcSpec Vmc.VmcX86 Vmc.VmcLane Vmc.VmcLists.
Import ListNotations.
Local Open Scope Z_scope.

Lemma Forall2_map_pw : forall (A B C : Type) (R : B -> C -> Prop) (f : A -> B) (g : A -> C) (l : list A),
  (forall k, R (f k) (g k)) -> Forall2 R (map f l) (map g l).
Proof. intros A B C R f g l H. induction l as [|x l IH]; simpl; constructor; auto. Qed.

Lemma g_mem_related : forall (v1 v2 : Z -> Z -> fp32) cf os nout p jd0 jd1,
  (forall r j, same_value (v1 r j) (v2 r j)) ->
  mem_related (g_mem v1 cf os nout p jd0 jd1) (g_mem v2 cf os nout p jd0 jd1).
Proof.
  intros v1 v2 cf os nout p jd0 jd1 H. unfold mem_related, g_mem.
  apply Forall2_map_pw. intro k. unfold g_cell.
  destruct ((k mod os <? cf) && vm_done2 p jd0 jd1 (k / os) (k mod os)); simpl.
  - apply H.
  - exact I.
Qed.

Lemma vx_vm_val_related : forall X W lo hi isf r j,
  vm_nn lo -> vm_nn hi -> same_value (vx_val X W lo hi isf r j) (vm_val X W lo hi isf r j).
Proof.
  intros X W lo hi isf r j Hlo Hhi.
  unfold vx_val, vm_val, vx_lane_bits, vm_lane_bits, vx_lane.
  unfold vm_nn in *.
  assert (Hr : forall f, 0 <= bits_of_fp32 f < 4294967296) by (intro f; exact (bits32_range f)).
  apply x86_lane_related_exact; try apply Hr.
  - rewrite isnan_x86_rv by (apply Hr). exact Hlo.
  - rewrite isnan_x86_rv by (apply Hr). exact Hhi.
Qed.

Lemma vx_final_related : forall X W lo hi R cf isf osf nout,
  vm_nn lo -> vm_nn hi ->
  mem_related (vx_final X W lo hi R cf isf osf nout) (vm_final X W lo hi R cf isf osf nout).
Proof.
  intros X W lo hi R cf isf osf nout Hlo Hhi.
  unfold vx_final, vm_final, vx_mem, vm_mem, vx_mem2, vm_mem2.
  apply g_mem_related. intros r j. apply vx_vm_val_related; assumption.
Qed.

Print Assumptions vx_final_related.
