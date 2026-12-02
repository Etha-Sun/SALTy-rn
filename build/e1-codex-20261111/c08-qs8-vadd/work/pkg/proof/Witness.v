(* Pure-domain witness, paired with the init-reachable native regression case.
   Memory separation and object layout are exercised by that C harness; this
   theorem checks the numerical/length/vsetvl part of the actual comparator Require. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C08 Require Import Qs8Spec.
Import ListNotations.
Open Scope Z_scope.
Lemma min_vsl : forall N,0<N -> vsl_ok N (fun a=>Z.min a N).
Proof.
 intros N HN a Ha. unfold vsetvl_rel.
 destruct (Z_le_gt_dec a N).
 - left; rewrite Z.min_l by lia; lia.
 - rewrite Z.min_r by lia. right.
   destruct (Z_lt_ge_dec a (2*N)); [left|right];lia.
Qed.
Definition witness_pure N :=
 0<1 /\ 1<=18446744073709551608 /\
 (1000<>0 /\ 2000<>0 /\ 3000<>0 /\ 4000<>0) /\
 Zlength (repeat 0 8)=1+7 /\ Zlength (repeat 0 8)=1+7 /\
 vsl_ok N (fun a=>Z.min a N) /\
 -128<=0<=127 /\ -128<=0<=127 /\
 -2097152<=1048576<=2097152 /\ -2097152<=1048576<=2097152 /\
 12<=30<=30 /\ -32768<=4<=32767 /\
 -128<= -128 <=127 /\ -128<=127<=127 /\
 -2147483648<=536870912<=2147483647.
Theorem witness_domain : forall N,0<N -> witness_pure N.
Proof.
 intros N HN. pose proof (min_vsl N HN) as HV.
 unfold witness_pure. repeat first [assumption|split]; try lia;
 vm_compute;reflexivity.
Qed.
Theorem witness_output :
 qs8_list 0 0 1048576 1048576 30 4 (-128) 127
  (sublist 0 1 (repeat 0 8)) (sublist 0 1 (repeat 0 8)) = [4].
Proof. vm_compute;reflexivity. Qed.
Print Assumptions witness_domain.
Print Assumptions witness_output.
