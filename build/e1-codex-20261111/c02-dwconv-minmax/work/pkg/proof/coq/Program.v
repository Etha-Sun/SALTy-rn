(* Pure whole-program models, following the historical DwProgram geometry and
   last-write state model. C-to-model refinements are checked by the four complete VC_Correct modules. *)
From Coq Require Import ZArith List Lia Bool.
From Dwconv Require Import Schedules.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.
Definition word64 (x : Z) := x mod 18446744073709551616.
Record Geometry := geometry {
 channels : Z; width : Z; table : Z; weights : Z; output : Z;
 table_stride : Z; output_increment : Z; input_offset : Z;
 input_pixel_stride : Z; zero : Z
}.
Definition address_at (base step pixel:Z) :=
 if Z.eqb pixel 0 then base else word64(base+pixel*step).
Definition ReadMemory := Z -> Z.
Definition OutMemory := Z -> Z.
Definition setcell (O : OutMemory) (p value : Z) : OutMemory :=
 fun q => if Z.eqb p q then value else O q.
Definition input_row (P : ReadMemory) (D : Geometry) (pixel tap : Z) :=
 let p := P (address_at (table D) (table_stride D) pixel + 8 * tap) in
 if Z.eqb p (zero D) then p
 else word64 (p + word64 (input_offset D + pixel * input_pixel_stride D)).
Definition out_address (D : Geometry) (pixel c : Z) :=
 address_at (output D) (4 * channels D + output_increment D) pixel + 4 * c.
Definition packed4_weight (F : ReadMemory) (D : Geometry) (c tap : Z) :=
 F (weights D + 4 * (16 * (c / 4) + 4 * tap + c mod 4)).
Definition a_value (F P : ReadMemory) (D : Geometry) (pixel c lo hi : Z) :=
 neon_lane (packed4_weight F D c 0)
 (F (input_row P D pixel 0 + 4*c)) (packed4_weight F D c 1)
 (F (input_row P D pixel 1 + 4*c)) (packed4_weight F D c 2)
 (F (input_row P D pixel 2 + 4*c)) (packed4_weight F D c 3) lo hi.
Definition A_result (F P : ReadMemory) (D : Geometry) (lo hi : Z) (O : OutMemory) :=
 fold_left (fun s pixel => fold_left
   (fun s c => setcell s (out_address D (Z.of_nat pixel) (Z.of_nat c))
                         (a_value F P D (Z.of_nat pixel) (Z.of_nat c) lo hi))
   (seq 0 (Z.to_nat (channels D))) s)
 (seq 0 (Z.to_nat (width D))) O.
Definition b_value (F P : ReadMemory) (D : Geometry) (base vl pixel lane lo hi : Z) :=
 let w := fun tap => F (weights D + 4 * (4*base + tap*vl + lane)) in
 let i := fun tap => F (input_row P D pixel tap + 4*(base+lane)) in
 bopt_lane (w 0) (i 0) (w 1) (i 1) (w 2) (i 2) (w 3) lo hi.
Definition B_chunk (F P : ReadMemory) (D : Geometry) (base vl lo hi : Z) (O : OutMemory) :=
 fold_left (fun s pixel => fold_left
   (fun s lane => setcell s (out_address D (Z.of_nat pixel) (base+Z.of_nat lane))
                   (b_value F P D base vl (Z.of_nat pixel) (Z.of_nat lane) lo hi))
   (seq 0 (Z.to_nat vl)) s)
 (seq 0 (Z.to_nat (width D))) O.
Fixpoint B_chunks (fuel : nat) (vf : Z -> Z) (F P : ReadMemory)
 (D : Geometry) (base remaining lo hi : Z) (O : OutMemory) : OutMemory :=
 match fuel with
 | Datatypes.O => O
 | S fuel' => if remaining <=? 0 then O else
   let vl := vf remaining in
   B_chunks fuel' vf F P D (base+vl) (remaining-vl) lo hi
     (B_chunk F P D base vl lo hi O)
 end.
Definition B_result (vf : Z -> Z) (F P : ReadMemory) (D : Geometry)
 (lo hi : Z) (O : OutMemory) :=
 B_chunks (Z.to_nat (channels D)) vf F P D 0 (channels D) lo hi O.

(* Concrete model of the sealed id=2 call, with distinct valid address regions.
   All four channels have identical logical data and identical packing. *)
Definition witness_geometry := geometry 4 1 256 1024 4096 24 0 0 0 8192.
Definition witness_ptrs (p : Z) :=
 if p =? 256 then 16384 else if p =? 264 then 32768 else 49152.
Definition witness_data (p : Z) :=
 if (1024 <=? p) && (p <? 1040) then 1266679808 else
 if (1056 <=? p) && (p <? 1088) then 1065353216 else
 if (32768 <=? p) && (p <? 32784) then 3414163456 else
 if (49152 <=? p) && (p <? 49168) then 1065353216 else 0.
Definition initial_output : OutMemory := fun _ => 0.
Lemma A_model_witness :
 A_result witness_data witness_ptrs witness_geometry 3422552064 1275068416 initial_output 4096 = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma B_model_witness : forall vf, vf 4 = 4 ->
 B_result vf witness_data witness_ptrs witness_geometry 3422552064 1275068416 initial_output 4096 = 1065353216.
Proof. intros vf H. cbv [B_result witness_geometry channels]. simpl B_chunks. rewrite H. vm_compute. reflexivity. Qed.
Lemma vsetvl_at_four : forall N vf, 4 <= N -> vsl_ok N vf -> vf 4 = 4.
Proof. intros N vf HN H. specialize (H 4 ltac:(lia)). unfold vsetvl_rel in H. lia. Qed.
Theorem whole_models_finite_counterexample : forall N vf,
 4 <= N -> vsl_ok N vf ->
 ~ observed
   (A_result witness_data witness_ptrs witness_geometry 3422552064 1275068416 initial_output 4096)
   (B_result vf witness_data witness_ptrs witness_geometry 3422552064 1275068416 initial_output 4096).
Proof.
 intros N vf HN Hv. rewrite A_model_witness, B_model_witness.
 - change (~ observed 0 1065353216).
   rewrite <- finite_witness_A_bits, <- finite_witness_B_bits.
   apply finite_schedules_not_related.
 - eapply vsetvl_at_four; eauto.
Qed.
Print Assumptions A_model_witness.
Print Assumptions B_model_witness.
Print Assumptions whole_models_finite_counterexample.
