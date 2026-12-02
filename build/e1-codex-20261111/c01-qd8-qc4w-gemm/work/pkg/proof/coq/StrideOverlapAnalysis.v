(* Code-analysis diagnostic only: no native memory experiment and no C-body
   refinement claim. A byte-overlapping output layout can expose ignored NaN
   payload bits as a number. The public output-layout domain needs a ruling. *)
From Coq Require Import ZArith.
Require Import PipelineBridge Observation.
Local Open Scope Z_scope.
Definition first_neon := neon_pipeline false false 0 1065353216 1065353216
 2143363909 3212836864 1065353216.
Definition first_rvv := rvv_pipeline 0 1065353216 1065353216
 2143363909 3212836864 1065353216.
Definition second_neon := neon_pipeline false false 0 1065353216 1065353216
 0 3212836864 1065353216.
Definition second_rvv := rvv_pipeline 0 1065353216 1065353216
 0 3212836864 1065353216.
Lemma lane_results : first_neon=2143363909 /\ first_rvv=2143289344 /\
 second_neon=0 /\ second_rvv=0.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* First tile writes bytes 0..63; second zero tile writes bytes 1..64.
   The final aligned word at offset 0 retains only the first tile's low byte. *)
Definition exposed_low_byte z := z mod 256.
Lemma overlapped_words : exposed_low_byte first_neon=69 /\ exposed_low_byte first_rvv=0.
Proof. vm_compute;split;reflexivity. Qed.
Lemma exposed_words_not_related :
 ~lane_related (exposed_low_byte first_neon) (exposed_low_byte first_rvv).
Proof. vm_compute;intros [H|[H _]];discriminate. Qed.
Print Assumptions lane_results.
Print Assumptions exposed_words_not_related.
