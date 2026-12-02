From Coq Require Import ZArith List Lia.
From Dwconv Require Export HeapWitnessBase CallWitnessData.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma hw_data_cells : forall xs M p,cells M p xs ->
 dw_data(hw_map p xs)(stt M p(p+4*Zlength xs)).
Proof.
 induction xs as[|x xs IH];intros M p H;cbn[hw_map dw_data cells]in *.
 - apply emp_stt;rewrite Zlength_nil;lia.
 - destruct H as[Hx Hxs]. rewrite Zlength_cons.
   pose proof(Zlength_nonneg xs).
   eapply sepcon_rng with(mid:=p+4);[lia|lia| |].
   + apply store_float_cell;[lia|exact Hx].
   + replace(p+4*Z.succ(Zlength xs))with(p+4+4*Zlength xs)by lia.
     apply IH;exact Hxs.
Qed.
Lemma hw_output_none : forall n M p,0<=p ->p mod 4=0 ->
 p+4*Z.of_nat n<=addr_max_unsigned ->
 (forall q,p<=q<p+4*Z.of_nat n ->M q=Noninit) ->
 dw_output(hw_addresses p n)(fun _=>None)(stt M p(p+4*Z.of_nat n)).
Proof.
 induction n as[|n IH];intros M p Hp Ha Hmax Hmem;
 cbn[hw_addresses dw_output dw_cells dw_output_cell].
 - apply emp_stt;lia.
 - rewrite Nat2Z.inj_succ in *.
   eapply sepcon_rng with(mid:=p+4);[lia|lia| |].
   + apply undef_float_rng;[lia| |intros i Hi;apply Hmem;lia].
     unfold isvalidptr_float,aligned_4;repeat split;lia.
   + replace(p+4*Z.succ(Z.of_nat n))with(p+4+4*Z.of_nat n)by lia.
     apply IH;try lia.
     * rewrite Z.add_mod by lia. rewrite Ha. reflexivity.
     * intros q Hq;apply Hmem;lia.
Qed.
Lemma hw_pointer_bytes : forall M p v b0 b1 b2 b3 b4 b5 b6 b7,
 isvalidptr p ->valid_ptr_value v ->merge_int64 b0 b1 b2 b3 b4 b5 b6 b7 v ->
 M p=value b0 ->M(p+1)=value b1 ->M(p+2)=value b2 ->M(p+3)=value b3 ->
 M(p+4)=value b4 ->M(p+5)=value b5 ->M(p+6)=value b6 ->M(p+7)=value b7 ->
 store_ptr p v(stt M p(p+8)).
Proof.
 intros M p v b0 b1 b2 b3 b4 b5 b6 b7 Hp Hv Hmerge H0 H1 H2 H3 H4 H5 H6 H7.
 unfold store_ptr.
 change((“isvalidptr p /\ valid_ptr_value v” && store_8byte p v)(stt M p(p+8))).
 split;[split;assumption|].
 exists b0,b1,b2,b3,b4,b5,b6,b7. split;[exact Hmerge|].
 eapply sepcon_rng with(mid:=p+1);[lia|lia| |].
 { eapply byte_rng;[lia|exact H0|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=p+2);[lia|lia| |].
 { eapply byte_rng;[lia|exact H1|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=p+3);[lia|lia| |].
 { eapply byte_rng;[lia|exact H2|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=p+4);[lia|lia| |].
 { eapply byte_rng;[lia|exact H3|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=p+5);[lia|lia| |].
 { eapply byte_rng;[lia|exact H4|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=p+6);[lia|lia| |].
 { eapply byte_rng;[lia|exact H5|apply Byte.eqm_refl]. }
 eapply sepcon_rng with(mid:=p+7);[lia|lia| |].
 { eapply byte_rng;[lia|exact H6|apply Byte.eqm_refl]. }
 eapply byte_rng;[lia|exact H7|apply Byte.eqm_refl].
Qed.
Print Assumptions hw_pointer_bytes.
Print Assumptions hw_data_cells.
