(* Output-map writes preserve the public floating observation. *)
From Coq Require Import ZArith List Bool Lia.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Tile Require Import GenericTileModel.
Local Open Scope Z_scope.
Lemma related_hc_put : forall A B p v w,
 state_related A B -> fp_related v w ->
 state_related (hc_output_put A p v) (hc_output_put B p w).
Proof.
 intros A B p v w HAB Hvw q;unfold hc_output_put,hc_put.
 destruct (Z.eqb q p);[exact Hvw|apply HAB].
Qed.
Lemma related_hc_write_values : forall xs ys,
 Forall2 fp_related xs ys -> forall A B p,
 state_related A B -> state_related (hc_write_values A p xs) (hc_write_values B p ys).
Proof.
 intros xs ys H;induction H;intros A B p HAB;cbn [hc_write_values];[exact HAB|].
 apply IHForall2;apply related_hc_put;assumption.
Qed.
Lemma related_hc_write_tile : forall A B output hs cs cn finish y c x V0 V1 W0 W1,
 state_related A B ->
 (forall lane,0<=lane<4 -> Forall2 fp_related (V0 lane) (W0 lane)) ->
 (forall lane,0<=lane<4 -> Forall2 fp_related (V1 lane) (W1 lane)) ->
 state_related (hc_write_tile A output hs cs cn finish y c x V0 V1)
 (hc_write_tile B output hs cs cn finish y c x W0 W1).
Proof.
 intros A B output hs cs cn finish y c x V0 V1 W0 W1 HAB H0 H1;unfold hc_write_tile.
 do 4 (apply related_hc_write_values;[apply H0;lia|]).
 do 4 (apply related_hc_write_values;[apply H1;lia|]).
 exact HAB.
Qed.
Print Assumptions related_hc_put.
Print Assumptions related_hc_write_values.
Print Assumptions related_hc_write_tile.
