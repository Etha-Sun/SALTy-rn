(* Completing a width range fills exactly the next four channels. *)
From Coq Require Import ZArith Bool Lia.
From C04Spec Require Import Model.
From C04Width Require Import WidthModel.
Local Open Scope Z_scope.
Lemma width_mask_complete_general : forall output hs cs cn y finish n k block p,
 4*block<cn -> 2*k=4*((n+1)/2) ->
 (written output hs cs (Z.min (4*block) cn) y (Z.min (y+2) finish) ((n+1)/2) p ||
  width_written output hs cs cn finish y block k p)=
 written output hs cs (Z.min (4*(block+1)) cn) y (Z.min (y+2) finish) ((n+1)/2) p.
Proof.
 intros output hs cs cn y finish n k block p Hb Hn.
 rewrite (Z.min_l (4*block) cn) by lia.
 unfold written,width_written; rewrite Hn.
 destruct (Z_le_dec (4*(block+1)) cn).
 - rewrite (Z.min_l (4*(block+1)) cn) by lia.
   apply Bool.eq_true_iff_eq; repeat rewrite Bool.orb_true_iff;repeat rewrite Bool.andb_true_iff;
   repeat rewrite Z.leb_le;repeat rewrite Z.ltb_lt;intuition lia.
 - rewrite (Z.min_r (4*(block+1)) cn) by lia.
   apply Bool.eq_true_iff_eq; repeat rewrite Bool.orb_true_iff;repeat rewrite Bool.andb_true_iff;
   repeat rewrite Z.leb_le;repeat rewrite Z.ltb_lt;intuition lia.
Qed.
Print Assumptions width_mask_complete_general.
