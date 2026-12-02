From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
From C03Gemm Require Import KernelSpec RowsHeap GemmModel Observations.
Require Import C03Msg35Support.Pairing.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition outputs_paired n k A W lo hi ca cb : Assertion :=
 EX X Y, “row_ok n k A W X lo hi /\ row_ok n k A W Y lo hi /\ values_agree n X Y” &&
 FloatArray.full ca n X ** FloatArray.full cb n Y.
Lemma row_ok_agreement n k A W X Y lo hi:
 row_ok n k A W X lo hi ->row_ok n k A W Y lo hi ->values_agree n X Y.
Proof.
 intros [HX OX][HY OY];split;[exact HX|split;[exact HY|]].
 intros j Hj;eapply results_agree;[exact(OX j Hj)|exact(OY j Hj)].
Qed.
Lemma public_done_split c cm n k A W lo hi:
 output_done 1 c cm n k [A] W lo hi |--EX X, “row_ok n k A W X lo hi” &&FloatArray.full c n X.
Proof.
 unfold output_done;left_intro Y;Intros_p HY.
 destruct HY as[_ HY];specialize(HY 0 ltac:(lia)).
 change(row_ok n k A W (Znth 0 Y []) lo hi)in HY.
 Exists(Znth 0 Y []).
 unfold input_rows,input_cell;change(row_indices 1)with[0].
 eapply derivable1_trans;[apply derivable1_iter_sepcon_l|].
 cbn[map fold_left];replace(c+0*cm)with c by lia;entailer!.
Qed.
Lemma public_done_join c cm n k A W lo hi X:
 row_ok n k A W X lo hi ->FloatArray.full c n X |--output_done 1 c cm n k [A] W lo hi.
Proof.
 intros HX;unfold output_done;Exists [X].
 assert(Hrows:rows_ok 1 n k [A] W [X] lo hi).
 { split;[reflexivity|intros i Hi;assert(i=0)by lia;subst;exact HX]. }
 apply _derivable1_andp_intros;[entailer!|].
 unfold input_rows,input_cell;change(row_indices 1)with[0].
 eapply derivable1_trans;[|apply derivable1_iter_sepcon_r].
 cbn[map fold_left];replace(c+0*cm)with c by lia;entailer!.
Qed.
Lemma public_pair_open ca cb cm n k A W lo hi:
 output_done 1 ca cm n k [A] W lo hi **output_done 1 cb cm n k [A] W lo hi |--
 EX X Y, “row_ok n k A W X lo hi /\row_ok n k A W Y lo hi /\values_agree n X Y” &&
 FloatArray.full ca n X **FloatArray.full cb n Y.
Proof.
 sep_apply(public_done_split ca cm n k A W lo hi);left_intro X;Intros_p HX.
 sep_apply(public_done_split cb cm n k A W lo hi);left_intro Y;Intros_p HY.
 Exists X Y;entailer!;apply(row_ok_agreement n k A W X Y lo hi HX HY).
Qed.
Lemma paired_public_posts ca cb cm n k A W lo hi:
 outputs_paired n k A W lo hi ca cb |--
 output_done 1 ca cm n k [A] W lo hi **output_done 1 cb cm n k [A] W lo hi.
Proof.
 unfold outputs_paired;left_intro X;left_intro Y;Intros_p H;destruct H as[HX[HY HE]].
 sep_apply(public_done_join ca cm n k A W lo hi X HX).
 sep_apply(public_done_join cb cm n k A W lo hi Y HY);entailer!.
Qed.
