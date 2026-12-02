(* Mathematical evaluation of the sealed finite witness. This theorem is not
   promoted to C-level inequivalence until the actual C bodies are proved
   against their respective contracts. No old per-package intrinsic model. *)
From Coq Require Import ZArith List Bool.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
Import ListNotations.
Local Open Scope Z_scope.

Definition witness_input : Z := 4096.
Definition witness_weights : Z := 8192.
Definition witness_zero : Z := 12288.
Definition witness_params : Z := 16384.
Definition witness_output : Z := 20480.
Definition one : Z := 1065353216.
Definition bias24 : Z := 1266679808.
Definition neg24 : Z := 3414163456.
Definition lo25 : Z := 3422552064.
Definition hi25 : Z := 1275068416.

Definition packed (i : Z) : Z :=
  if i <? 4 then bias24 else
  if (8 <=? i) && (i <? 12) then one else
  if (16 <=? i) && (i <? 20) then neg24 else 0.
Definition cells (base : Z) (values : list Z) : ROMap :=
  map (fun iv => (base+4*Z.of_nat(fst iv),fp32_of_bits(snd iv)))
    (combine (seq 0 (length values)) values).
Definition witness_memory : ROMap :=
  cells (witness_input-12) ([0;0;0] ++ repeat one 75 ++ [0;0;0]) ++
  cells (witness_zero-12) (repeat 0 21) ++
  cells witness_weights (map (fun i => packed (Z.of_nat i)) (seq 0 112)) ++
  cells witness_params [lo25;hi25].
Definition witness_initial : OutState := fun _ => Some (fp32_of_bits 1123418112).
Definition output_A := named_A witness_memory witness_initial witness_input witness_zero witness_weights
  witness_output 5 5 1 4 12 36 0 3 lo25 hi25.
Definition output_B := named_B witness_memory witness_initial witness_input witness_zero witness_weights
  witness_output 5 5 1 4 12 36 0 3 lo25 hi25.

Theorem finite_A_pixel :
  result_A witness_memory witness_input witness_zero witness_weights 5 5 1 4 0 1 1 lo25 hi25 = 0.
Proof. vm_compute. reflexivity. Qed.
Theorem finite_B_pixel :
  result_B witness_memory witness_input witness_zero witness_weights 5 5 1 4 0 1 1 lo25 hi25 = one.
Proof. vm_compute. reflexivity. Qed.
Theorem finite_outputs_not_related : ~ state_related output_A output_B.
Proof.
  intro H. specialize (H (witness_output+16)).
  change (fp_related (fp32_of_bits 0) (fp32_of_bits one)) in H.
  destruct H as [H | [H _]]; vm_compute in H; discriminate.
Qed.
Print Assumptions finite_A_pixel.
Print Assumptions finite_B_pixel.
Print Assumptions finite_outputs_not_related.
