(* MSG-02v: exact control equivalence, including K=0 and a negative final
   mathematical remainder. This is count evidence, not a kernel body proof. *)
From Coq Require Import ZArith Lia List.
Import ListNotations.
Local Open Scope Z_scope.
Definition unsigned_start K := if 9 <? K then K-9 else 0.
Definition unsigned_step r := if 9 <? r then r-9 else 0.
Lemma unsigned_start_max : forall K, unsigned_start K=Z.max 0 (K-9).
Proof. intros;unfold unsigned_start;destruct(Z.ltb_spec 9 K);[rewrite Z.max_r|rewrite Z.max_l];lia. Qed.
Lemma unsigned_step_max : forall r, unsigned_step r=Z.max 0 (r-9).
Proof. intros;unfold unsigned_step;destruct(Z.ltb_spec 9 r);[rewrite Z.max_r|rewrite Z.max_l];lia. Qed.
Lemma unsigned_start_safe : forall K,
 0<=K<=18446744073709551615 ->0<=unsigned_start K<=18446744073709551615.
Proof. intros;rewrite unsigned_start_max;destruct(Z_le_gt_dec 0(K-9));[rewrite Z.max_r|rewrite Z.max_l];lia. Qed.
Lemma unsigned_step_progress : forall r,
 0<r<=18446744073709551615 ->0<=unsigned_step r<r.
Proof. intros;rewrite unsigned_step_max;destruct(Z_le_gt_dec 0(r-9));[rewrite Z.max_r|rewrite Z.max_l];lia. Qed.
Fixpoint signed_trace (fuel:nat)(r:Z):list Z :=
 match fuel with O=>[]|S n=>if 0<?r then r::signed_trace n(r-9)else[]end.
Fixpoint unsigned_trace (fuel:nat)(r:Z):list Z :=
 match fuel with O=>[]|S n=>if 0<?r then r::unsigned_trace n(unsigned_step r)else[]end.
Lemma signed_unsigned_trace : forall n r,
 signed_trace n r=unsigned_trace n(Z.max 0 r).
Proof.
 induction n;intros r;[reflexivity|].
 destruct(0<?r)eqn:E.
 - apply Z.ltb_lt in E;rewrite Z.max_r by lia.
   cbn[signed_trace unsigned_trace];assert(B:(0<?r)=true)by(apply Z.ltb_lt;lia).
   rewrite B;f_equal;rewrite unsigned_step_max;apply IHn.
 - apply Z.ltb_ge in E;rewrite Z.max_l by lia.
   cbn[signed_trace unsigned_trace];assert(B:(0<?r)=false)by(apply Z.ltb_ge;lia).
   rewrite B;reflexivity.
Qed.
Lemma whole_count_trace : forall n K,
 signed_trace n (K-9)=unsigned_trace n(unsigned_start K).
Proof. intros;rewrite unsigned_start_max;apply signed_unsigned_trace. Qed.
Lemma small_and_large_examples :
 unsigned_start 0=0 /\ unsigned_start 9=0 /\ unsigned_start 10=1 /\
 unsigned_step 1=0 /\ unsigned_start 2147549184=2147549175.
Proof. vm_compute;tauto. Qed.
Print Assumptions unsigned_start_max.
Print Assumptions unsigned_step_max.
Print Assumptions unsigned_start_safe.
Print Assumptions unsigned_step_progress.
Print Assumptions signed_unsigned_trace.
Print Assumptions whole_count_trace.
Print Assumptions small_and_large_examples.
