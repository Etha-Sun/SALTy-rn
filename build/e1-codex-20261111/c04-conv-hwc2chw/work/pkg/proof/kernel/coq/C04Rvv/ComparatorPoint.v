(* A numerical-zero observation cannot also be a numerical-one observation. *)
From Coq Require Import ZArith Bool.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
Local Open Scope Z_scope.
Lemma zero_related_excludes_one : forall a,
 fp_related a(fp32_of_bits 0) ->~fp_related a(fp32_of_bits 1065353216).
Proof.
 intros a [HE|[HN HZ]];[|vm_compute in HZ;discriminate].
 destruct a as [s|s|s pl Hpl|s m e Hb];destruct s;
 vm_compute in HE;try discriminate;
 intros [H1|[Hnan Hnone]];vm_compute in H1||vm_compute in Hnan;discriminate.
Qed.
Print Assumptions zero_related_excludes_one.
