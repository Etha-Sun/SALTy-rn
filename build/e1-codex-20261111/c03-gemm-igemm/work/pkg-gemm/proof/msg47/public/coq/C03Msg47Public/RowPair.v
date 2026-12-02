From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
From C03Gemm Require Import KernelSpec RowsHeap GemmModel Observations.
Require Import C03Msg35Support.Pairing.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma row_models_agree n k A W X Y lo hi:
 row_ok n k A W X lo hi -> row_ok n k A W Y lo hi -> values_agree n X Y.
Proof.
 intros [HX OX][HY OY];split;[exact HX|split;[exact HY|]].
 intros j Hj;eapply results_agree;[exact(OX j Hj)|exact(OY j Hj)].
Qed.
Lemma rows_values_agree_at mr n k A W X Y lo hi i:
 rows_ok mr n k A W X lo hi -> rows_ok mr n k A W Y lo hi -> 0<=i<mr ->
 values_agree n (Znth i X []) (Znth i Y []).
Proof.
 intros [_ HX][_ HY]Hi;apply(row_models_agree n k (Znth i A []) W _ _ lo hi);auto.
Qed.
Lemma done_open_at mr c cm n k A W lo hi i:
 0<=i<mr -> output_done mr c cm n k A W lo hi |--
 EX X, “rows_ok mr n k A W X lo hi” &&
 FloatArray.full (c+i*cm) n (Znth i X []) ** input_except mr c cm n X i.
Proof.
 intros Hi;unfold output_done;left_intro X;Intros_p HX.
 sep_apply(input_open mr c cm n X i Hi);unfold input_cell.
 Exists X;entailer!.
Qed.
Lemma done_join_rows mr c cm n k A W lo hi X:
 rows_ok mr n k A W X lo hi -> input_rows mr c cm n X |-- output_done mr c cm n k A W lo hi.
Proof. intros HX;unfold output_done;Exists X;entailer!. Qed.
Definition paired_row mr ca cma cb cmb n k A W lo hi i : Assertion :=
 EX X Y, “rows_ok mr n k A W X lo hi /\ rows_ok mr n k A W Y lo hi /\
 values_agree n (Znth i X []) (Znth i Y [])” &&
 FloatArray.full (ca+i*cma) n (Znth i X []) ** FloatArray.full (cb+i*cmb) n (Znth i Y []) **
 input_except mr ca cma n X i ** input_except mr cb cmb n Y i.
Lemma public_pair_open_at mr ca cma cb cmb n k A W lo hi i:
 0<=i<mr -> output_done mr ca cma n k A W lo hi ** output_done mr cb cmb n k A W lo hi |--
 paired_row mr ca cma cb cmb n k A W lo hi i.
Proof.
 intros Hi.
 sep_apply(done_open_at mr ca cma n k A W lo hi i Hi);left_intro X;Intros_p HX.
 sep_apply(done_open_at mr cb cmb n k A W lo hi i Hi);left_intro Y;Intros_p HY.
 unfold paired_row;Exists X Y;entailer!.
 apply(rows_values_agree_at mr n k A W X Y lo hi i HX HY Hi).
Qed.
Lemma public_pair_close_at mr ca cma cb cmb n k A W lo hi i:
 0<=i<mr -> paired_row mr ca cma cb cmb n k A W lo hi i |--
 output_done mr ca cma n k A W lo hi ** output_done mr cb cmb n k A W lo hi.
Proof.
 intros Hi;unfold paired_row;left_intro X;left_intro Y;Intros_p H.
 destruct H as[HX[HY HE]].
 pose proof(input_close mr ca cma n X i Hi)as CX;unfold input_cell in CX;sep_apply CX.
 pose proof(input_close mr cb cmb n Y i Hi)as CY;unfold input_cell in CY;sep_apply CY.
 sep_apply(done_join_rows mr ca cma n k A W lo hi X HX).
 sep_apply(done_join_rows mr cb cmb n k A W lo hi Y HY);entailer!.
Qed.
Set Printing All.
Print Assumptions row_models_agree.
Print Assumptions rows_values_agree_at.
Print Assumptions done_open_at.
Print Assumptions done_join_rows.
Print Assumptions public_pair_open_at.
Print Assumptions public_pair_close_at.
