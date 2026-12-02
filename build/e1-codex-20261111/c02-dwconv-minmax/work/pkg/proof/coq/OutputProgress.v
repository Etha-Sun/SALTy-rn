From Coq Require Import ZArith List Lia FunctionalExtensionality.
From AUXLib Require Import ListLib.
From Dwconv Require Export SourceFacts OutputBorrow.
Import ListNotations. Local Open Scope Z_scope.
Lemma dw_related_put : forall W D initial E A p expected actual,
 dw_result_related W D initial E A -> dw_written D p ->
 dw_observe actual expected ->
 dw_result_related W D initial (dw_output_put E p expected)(dw_output_put A p actual).
Proof.
 intros W D initial E A p expected actual [Hr Hframe] Hw Hv. split.
 - intros q Hq. unfold dw_output_put,dw_put.
   destruct(Z.eqb_spec q p)as[->|Hne];[exact Hv|apply Hr;assumption].
 - intros q Hq Hnot. unfold dw_output_put,dw_put.
   destruct(Z.eqb_spec q p)as[->|Hne];[contradiction|apply Hframe;assumption].
Qed.
Lemma dw_related_span : forall actual expected,
 Forall2 dw_observe actual expected -> forall W D initial E A p,
 dw_result_related W D initial E A ->
 (forall i,0<=i<Zlength expected ->dw_written D(p+4*i)) ->
 dw_result_related W D initial(dw_write_span E p expected)(dw_write_span A p actual).
Proof.
 intros actual expected H. induction H;intros W D initial E A p Hr Hw;cbn[dw_write_span];[exact Hr|].
 apply IHForall2.
 - apply dw_related_put;[exact Hr| |exact H].
   replace p with(p+4*0)by lia. apply Hw. rewrite Zlength_cons. pose proof(Zlength_nonneg l');lia.
 - intros i Hi. replace(p+4+4*i)with(p+4*(i+1))by lia.
   apply Hw. rewrite Zlength_cons. lia.
Qed.
Lemma dw_fold_seq_span : forall n start base f O,
 fold_left(fun s i=>dw_output_put s(base+4*Z.of_nat i)(f i))(seq start n)O=
 dw_write_span O(base+4*Z.of_nat start)(map f(seq start n)).
Proof.
 induction n as[|n IH];intros start base f O;cbn[seq map fold_left dw_write_span];[reflexivity|].
 rewrite IH. replace(base+4*Z.of_nat start+4)with(base+4*Z.of_nat(S start))by lia. reflexivity.
Qed.
Lemma dw_A_channels_step : forall F P D pixel count more lo hi O,
 0<=count -> 0<=more ->
 dw_A_channels F P D pixel(count+more)lo hi O=
 dw_write_span(dw_A_channels F P D pixel count lo hi O)(dw_output_at D pixel+4*count)
 (map(fun i=>dw_a_value F P D pixel(Z.of_nat i)lo hi)(seq(Z.to_nat count)(Z.to_nat more))).
Proof.
 intros. unfold dw_A_channels. rewrite Z2Nat.inj_add by lia.
 rewrite seq_app,fold_left_app. rewrite (dw_fold_seq_span (Z.to_nat more) (Z.to_nat count)). rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma dw_A_pixels_step : forall F P D pixel lo hi O,
 0<=pixel -> dw_A_pixels F P D(pixel+1)lo hi O=
 dw_A_channels F P D pixel(channels D)lo hi(dw_A_pixels F P D pixel lo hi O).
Proof.
 intros. unfold dw_A_pixels. rewrite Z2Nat.inj_add by lia.
 rewrite seq_app,fold_left_app. change(Z.to_nat 1)with 1%nat. cbn[seq fold_left Nat.add].
 rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma dw_B_pixels_step : forall F P D base vl pixel lo hi O,
 0<=pixel -> dw_B_pixels F P D base vl(pixel+1)lo hi O=
 dw_B_pixel F P D base vl pixel lo hi(dw_B_pixels F P D base vl pixel lo hi O).
Proof.
 intros. unfold dw_B_pixels. rewrite Z2Nat.inj_add by lia.
 rewrite seq_app,fold_left_app. change(Z.to_nat 1)with 1%nat. cbn[seq fold_left Nat.add].
 rewrite Z2Nat.id by lia. reflexivity.
Qed.
Print Assumptions dw_related_span.
Print Assumptions dw_A_channels_step.
Print Assumptions dw_B_pixels_step.
Lemma dw_B_inner_initial : forall vf F P D base vl lo hi O,
 dw_B_inner_progress vf F P D base vl 0 lo hi O=dw_B_progress vf F P D base lo hi O.
Proof. reflexivity. Qed.
Lemma dw_map_seq_add : forall(A:Type)(f:Z->A)n start,
 map(fun i=>f(Z.of_nat i))(seq start n)=
 map(fun i=>f(Z.of_nat start+Z.of_nat i))(seq 0 n).
Proof.
 intros A f n. induction n as[|n IH];intros start;cbn[seq map];[reflexivity|].
 rewrite Z.add_0_r. f_equal. rewrite IH.
 rewrite <-seq_shift,map_map. apply map_ext. intros i. f_equal;lia.
Qed.
