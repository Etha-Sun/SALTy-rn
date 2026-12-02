(* The approved B prefix domain covers each segment-load row window. *)
From Coq Require Import ZArith Bool Lia.
From C04Spec Require Import Model Memory.
Local Open Scope Z_scope.
Lemma b_row_prefix_window : forall F input zero h n row,
 0<h ->0<n ->b_prefix_domain F input zero h n ->
 window F (row_base input zero h n row-12) (3*n+6).
Proof.
 intros F input zero h n row HH HN HD.
 unfold b_prefix_domain in HD;destruct HD as [Hfi [Hfz [Hwi Hwz]]].
 unfold row_base;destruct ((row<?0)||(h<=?row)) eqn:E;[exact Hwz|].
 apply Bool.orb_false_iff in E;destruct E as [EL EH];apply Z.ltb_ge in EL;apply Z.leb_gt in EH.
 eapply window_sub;[exact Hwi|lia|nia| |].
 - replace (input+12*row*n-12-(input-12)) with ((3*row*n)*4) by ring;apply Z.mod_mul;lia.
 - replace (input+12*row*n-12-(input-12)) with ((3*row*n)*4) by ring;rewrite Z.div_mul by lia;nia.
Qed.
Lemma b_row_prefix_footprint : forall F input zero h n row,
 0<h ->0<n ->b_prefix_domain F input zero h n ->
 footprint (row_base input zero h n row-12) (3*n+6).
Proof.
 intros F input zero h n row HH HN HD.
 unfold b_prefix_domain in HD;destruct HD as [Hfi [Hfz [Hwi Hwz]]].
 unfold row_base;destruct ((row<?0)||(h<=?row)) eqn:E;[exact Hfz|].
 apply Bool.orb_false_iff in E;destruct E as [EL EH];apply Z.ltb_ge in EL;apply Z.leb_gt in EH.
 unfold footprint in *;nia.
Qed.
Lemma b_row_prefix_readable : forall F input zero h n row,
 0<h ->0<n ->b_prefix_domain F input zero h n ->
 readable F (row_base input zero h n row-12) (3*n+6).
Proof. intros;apply window_readable;eapply b_row_prefix_window;eassumption. Qed.
Print Assumptions b_row_prefix_window.
Print Assumptions b_row_prefix_footprint.
Print Assumptions b_row_prefix_readable.
