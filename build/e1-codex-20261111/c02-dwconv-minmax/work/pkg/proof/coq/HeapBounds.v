(* Consequences of existing typed ownership, never extra Require conditions. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Dwconv Require Export SourceModel OutputBorrow.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition dw_output_addresses(W:list Z):Prop :=
 forall p,In p W -> 0<=p /\ p+4<=18446744073709551616.
Lemma dw_output_cell_bound : forall p v,
 dw_output_cell p v |-- “0<=p /\ p+4<=18446744073709551616” && dw_output_cell p v.
Proof.
 intros p [v|];cbn[dw_output_cell].
 - unfold store_float,bits_of_float_value. cbn. Intros.
   entailer!;unfold isvalidptr_float in *;
   change addr_max_unsigned with 18446744073709551615 in *;lia.
 - unfold undef_store_float. Intros. entailer!;unfold isvalidptr_float in *;
   change addr_max_unsigned with 18446744073709551615 in *;lia.
Qed.
Lemma dw_output_bounds : forall W O,
 dw_output W O |-- “dw_output_addresses W” && dw_output W O.
Proof.
 induction W as[|p W IH];intros O;unfold dw_output in *;cbn[dw_cells].
 - entailer!;unfold dw_output_addresses;intros q H;inversion H.
 - eapply derivable1_trans.
   + apply derivable1_sepcon_mono;[exact(dw_output_cell_bound p(O p))|exact(IH O)].
   + Intros.
     entailer!;unfold dw_output_addresses in *;intros q[Hq|Hq];[subst q;assumption|eauto].
Qed.
Lemma dw_write_window_bounds : forall W p n,
 dw_output_addresses W -> dw_write_window W p n -> 0<n ->
 0<=p /\ p+4*n<=18446744073709551616.
Proof.
 intros W p n Hb[Hp[Hn Hw]] Hpos. split;[lia|].
 specialize(Hw(n-1)ltac:(lia)). specialize(Hb _ Hw). lia.
Qed.
Print Assumptions dw_output_bounds.
