(* Actual write-fold reference model reused from the historical packw package.
   These theorems formalize the original counterexample's legal parameters and
   the offending RVV store for ALL initial tuple contents. They do not assert
   that the complete current C body has discharged its QCP VC interface. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From X32Packw Require Import MainModel.
From VektoRvv Require Import RvvModel.
From C17Packw Require Import PaddingFacts.
Import ListNotations.
Open Scope Z_scope.

Definition c17_F : PWMap := [(4096,1073741824);(4100,1065353216)].
Definition c17_G (bias : Z) : PWCall :=
  {| pw_groups:=1; pw_channels:=1; pw_depth:=1; pw_extra_bytes:=0;
     pw_weights:=4096; pw_bias:=bias; pw_output_base:=8192 |}.
Definition c17_W : list Z := [8192;8196;8200;8204].
Definition c17_O : PWOutput := fun _ => Some 3735928559.

Lemma c17_weight_window : pw_window c17_F 4096 1.
Proof.
  unfold pw_window; repeat split; try lia.
  intros i Hi. assert (i=0) by lia. subst i. vm_compute. auto.
Qed.
Lemma c17_bias_window : pw_window c17_F 4100 1.
Proof.
  unfold pw_window; repeat split; try lia.
  intros i Hi. assert (i=0) by lia. subst i. vm_compute. auto.
Qed.

Lemma c17_map_valid : pw_input_map_valid c17_F.
Proof.
  unfold pw_input_map_valid, c17_F, pw_word; cbn.
  split.
  - repeat constructor; cbn; intuition discriminate.
  - constructor.
    + change (0 <= 1073741824 < 4294967296). lia.
    + constructor.
      * change (0 <= 1065353216 < 4294967296). lia.
      * constructor.
Qed.

Lemma c17_call_inputs : forall b, b=0 \/ b=4100 -> pw_call_inputs c17_F (c17_G b).
Proof.
  intros b Hb.
  assert (HB : b=0 \/ (0<b /\ b mod 4=0 /\
    b+4*1*1<18446744073709551616 /\ pw_window c17_F b (1*1))).
  { destruct Hb as [-> | ->]; [left; reflexivity|right].
    split; [lia|]. split; [reflexivity|]. split; [lia|exact c17_bias_window]. }
  unfold pw_call_inputs, c17_G; cbn.
  repeat (first [exact c17_weight_window | exact c17_map_valid | exact HB | split]);
    try lia; try reflexivity.
Qed.

Lemma c17_storage : forall b, b=0 \/ b=4100 ->
  pw_program_storage c17_F c17_W (c17_G b).
Proof.
  intros b Hb. split; [apply c17_call_inputs; exact Hb|]. split.
  - unfold c17_W. repeat constructor; cbn; intuition discriminate.
  - intros i Hi.
    change (0 <= i < 4) in Hi.
    change (In (8192+4*i) [8192;8196;8200;8204]).
    assert (i=0 \/ i=1 \/ i=2 \/ i=3) by lia.
    destruct H as [-> | [-> | [-> | ->]]]; vm_compute; auto.
Qed.

Lemma c17_A_bias_padding :
  pw_program c17_F (c17_G 4100) c17_O 8204 = Some 3735928559.
Proof. vm_compute. reflexivity. Qed.
Lemma c17_A_null_header :
  pw_program c17_F (c17_G 0) c17_O 8196 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Definition c17_rvv_tail (N:Z) (T W:list Z) : list Z :=
  rv_vsseg_list 2 N 1
    (rv_vset_list N 1 (rv_vset_list N 0 T W) (rv_vmv_v_x_u32_list N 0)).

Lemma c17_vl_one : forall N vf, 0<N -> vsl_ok N vf -> vsl_app vf 1 = 1.
Proof.
  intros N vf HN Hv.
  pose proof (vsl_ok_bounds N vf 1 HN Hv ltac:(lia)).
  unfold vsl_app. lia.
Qed.

(* VL=1 is forced for AVL=1 at these VLMAX values by the library's vsl_ok.
   The offending write is observable regardless of the initial tuple/tails. *)
Theorem c17_weight_counterexample : forall N T W,
  0 < N -> Zlength T = 2*N ->
  pw_program c17_F (c17_G 4100) c17_O <>
  pw_output_put (pw_program c17_F (c17_G 4100) c17_O) 8204
    (Znth 1 (c17_rvv_tail N T W) 0).
Proof.
  intros N T W HN HT Heq.
  pose proof (f_equal (fun f : PWOutput => f 8204) Heq) as H.
  cbv beta in H.
  rewrite c17_A_bias_padding in H.
  change (Some 3735928559 = Some (Znth 1 (c17_rvv_tail N T W) 0)) in H.
  unfold c17_rvv_tail in H.
  rewrite rvv_odd_padding_zero in H by assumption.
  discriminate.
Qed.

(* The original Bopt stores only the first header word in its NULL/odd case.
   The second bias word retains O while A's two-lane store clears it. *)
Definition c17_B_null_header : PWOutput := pw_output_put c17_O 8192 0.
Theorem c17_null_bias_counterexample :
  pw_program c17_F (c17_G 0) c17_O <> c17_B_null_header.
Proof.
  intro H. pose proof (f_equal (fun f : PWOutput => f 8196) H) as Hp.
  cbv beta in Hp.
  rewrite c17_A_null_header in Hp. vm_compute in Hp. discriminate.
Qed.

Corollary c17_weight_counterexample_vlens : forall N T W,
  (N=8 \/ N=16 \/ N=32) -> Zlength T = 2*N ->
  pw_program c17_F (c17_G 4100) c17_O <>
  pw_output_put (pw_program c17_F (c17_G 4100) c17_O) 8204
    (Znth 1 (c17_rvv_tail N T W) 0).
Proof. intros. apply c17_weight_counterexample; [lia|assumption]. Qed.

Print Assumptions c17_storage.
Print Assumptions c17_weight_counterexample.
Print Assumptions c17_weight_counterexample_vlens.
Print Assumptions c17_null_bias_counterexample.
