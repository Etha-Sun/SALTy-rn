(* Width-loop progress: no new public input assumptions or intrinsic contracts. *)
From Coq Require Import ZArith List Bool Lia.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
Local Open Scope Z_scope.
Definition width_carry F base n k :=
 if Z.eqb k 0 then NeonLib.n_vmovq_n_f32 (fp32_of_bits 0)
 else NeonLib.n_vld1q_f32 (NeonLib.win_get (3*k-4) 4 (snapshot F base n)).
Definition width_written output hs cs channels finish y block k p :=
 let d:=p-output in let c:=d/cs in let r:=d mod cs in let yy:=r/hs in let b:=r mod hs in
 (0<=?d) && (0<=?c) && (c<?channels) && (4*block<=?c) && (c<?4*block+4) &&
 (y<=?yy) && (yy<?Z.min (y+2) finish) && (0<=?b) && (b mod 4 =? 0) && (b<?2*k).
Definition width_state F O0 input zero weights output H N top channels hs cs finish y block k lo hi : OutState := fun p =>
 let d:=p-output in let c:=d/cs in let r:=d mod cs in let yy:=r/hs in let b:=r mod hs in
 if width_written output hs cs channels finish y block k p
 then Some (fp32_of_bits (result_A F input zero weights H N top channels c yy (b/4) lo hi)) else O0 p.
Definition width_progress F O0 OC input zero weights output H N top channels hs cs finish y block k lo hi :=
 (k=0 /\ OC=O0) \/
 (0<k /\ state_related OC (width_state F O0 input zero weights output H N top channels hs cs finish y block k lo hi) /\
 forall p, width_written output hs cs channels finish y block k p=false -> OC p=O0 p).
Definition prefix_frame (O OC:OutState) output hs cs channels start finish y done ow := forall p,
 (written output hs cs channels start y ow p ||
  written output hs cs (Z.min done channels) y (Z.min (y+2) finish) ow p)=false -> OC p=O p.
Lemma width_progress_initial : forall F O i z w o h n t c hs cs e y b lo hi,
 width_progress F O O i z w o h n t c hs cs e y b 0 lo hi.
Proof. intros; left; auto. Qed.
Lemma width_counter_step : forall n k iw,
 0<=k<=n -> k mod 4=0 -> iw=n-k -> 4<=iw ->
 0<=k+4<=n /\ (k+4) mod 4=0 /\ iw-4=n-(k+4).
Proof. intros; repeat split; try lia. rewrite Z.add_mod by lia. rewrite H0. reflexivity. Qed.
Lemma width_counter_exit : forall n k iw,
 0<=k<=n -> k mod 4=0 -> iw=n-k -> iw<4 ->
 0<=iw<4 /\ n-k<4 /\ k=4*(n/4).
Proof.
 intros n k iw Hk Hmod He Hi. split; [lia|]. split; [lia|].
 pose proof (Z.div_mod n 4 ltac:(lia)) as Hn.
 pose proof (Z.div_mod k 4 ltac:(lia)) as Hq.
 assert (Hdiv:n/4=k/4).
 { symmetry. apply Z.div_unique with (r:=n-k); lia. }
 lia.
Qed.
Lemma width_domain_bound : forall F i z w p h n t s e c,
 input_domain F i z w p h n t s e c -> 0<n<2^63.
Proof.
 intros. unfold input_domain,footprint in H. assert (0<n) by tauto.
 assert (0<h) by tauto. assert (0<i /\ i+4*(3*h*n+3)<=2^64) by tauto. nia.
Qed.
Print Assumptions width_progress_initial.
Print Assumptions width_counter_step.
Print Assumptions width_counter_exit.
Print Assumptions width_domain_bound.
Lemma width_input_step : forall base k, base+12*k+48=base+12*(k+4).
Proof. intros; ring. Qed.
Lemma width_output_step : forall base k, base+2*k+8=base+2*(k+4).
Proof. intros; ring. Qed.
Lemma width_carry_step : forall F base n k, 0<=k ->
 width_carry F base n (k+4)=NeonLib.n_vld1q_f32 (NeonLib.win_get (3*k+8) 4 (snapshot F base n)).
Proof. intros; unfold width_carry; destruct (Z.eqb_spec (k+4) 0); [lia|]. f_equal. replace (3*(k+4)-4) with (3*k+8) by ring. reflexivity. Qed.
Lemma width_remaining_step : forall iw, 4<=iw -> Z.quot (iw-4+1) 2=Z.quot (iw+1) 2-2.
Proof.
 intros. repeat rewrite Z.quot_div_nonneg by lia.
 replace (iw-4+1) with ((iw+1)+(-2)*2) by ring.
 rewrite Z.div_add by lia. lia.
Qed.
Print Assumptions width_input_step.
Print Assumptions width_output_step.
Print Assumptions width_carry_step.
Print Assumptions width_remaining_step.

Lemma width_remaining_bound : forall iw, 0<=iw -> iw<=2*Z.quot (iw+1) 2.
Proof.
 intros. rewrite Z.quot_div_nonneg by lia.
 pose proof (Z.div_mod (iw+1) 2 ltac:(lia)).
 pose proof (Z.mod_pos_bound (iw+1) 2 ltac:(lia)). lia.
Qed.
Print Assumptions width_remaining_bound.
