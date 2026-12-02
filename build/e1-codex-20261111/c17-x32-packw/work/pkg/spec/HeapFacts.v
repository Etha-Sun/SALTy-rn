From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic Mem ConAssertion.
From SetsClass Require Import SetsClass.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition c17_heap_state (m:mem) : Snaive_C_Rules64.model :=
 {| ConAssertion.s_mem:=m; ConAssertion.s_STS:=fun _=>True; ConAssertion.s_token:=fun _=>False |}.
Fixpoint c17_byte_heap (L:list(Z*Z)) : mem :=
 match L with []=>empty_mem |(p,v)::T=>mem_byte_update(c17_byte_heap T)p v end.
Fixpoint c17_byte_assert (L:list(Z*Z)) : Assertion :=
 match L with []=>emp |(p,v)::T=>store_byte p v ** c17_byte_assert T end.
Lemma c17_byte_heap_missing : forall L p,
 ~In p(map fst L) -> c17_byte_heap L p=Noperm.
Proof.
 intros cells;induction cells as[|[q v]T IH];intros p H;cbn[c17_byte_heap];[reflexivity|].
 unfold mem_byte_update,addr_eqb.
 destruct(Z.eqb_spec p q);[subst p;exfalso;apply H;left;reflexivity|].
 apply IH. intro Hin. apply H. right;exact Hin.
Qed.
Lemma c17_byte_heap_satisfies : forall L,NoDup(map fst L)->
 c17_byte_assert L(c17_heap_state(c17_byte_heap L)).
Proof.
 intros cells;induction cells as[|[p v]T IH];intro Hnd.
 - cbn[c17_byte_assert c17_byte_heap].
   unfold emp,is_unit,ConAssertion.state_empty,c17_heap_state;cbn.
   repeat split;intros;try reflexivity;tauto.
 - inversion Hnd as[|? ? Hnot Htail];subst.
   cbn[c17_byte_assert c17_byte_heap]. unfold sepcon.
   exists(c17_heap_state(single_byte_mem p v)),(c17_heap_state(c17_byte_heap T)).
   split.
   + unfold join,ConAssertion.state_join,c17_heap_state;cbn.
     split.
     * apply mem_join_comm. apply mem_join_single_mem_update_l.
       apply c17_byte_heap_missing. exact Hnot.
     * unfold ConAssertion.TokenSet_join,ConAssertion.STS_state_join.
       sets_unfold;tauto.
   + split.
     * unfold store_byte,Snaive_C_Rules64.mstore,c17_heap_state;cbn.
       exists v. split;[apply Byte.eqm_refl|]. repeat split;try reflexivity;tauto.
     * apply IH;exact Htail.
Qed.
Print Assumptions c17_byte_heap_satisfies.
Lemma c17_byte_assert_app : forall L R,
 c17_byte_assert(L++R) --||-- c17_byte_assert L ** c17_byte_assert R.
Proof.
 intros cells;induction cells as[|[p v]T IH];intro R;cbn[app c17_byte_assert].
 - split;entailer!.
 - destruct(IH R)as[Hforward Hback]. split.
   + sep_apply Hforward;entailer!.
   + sep_apply Hback;entailer!.
Qed.
Lemma c17_four_bytes_uint : forall p v a b c d,
 isvalidptr_int p ->0<=v<=Int.max_unsigned ->merge_int a b c d v ->
 c17_byte_assert[(p,a);(p+1,b);(p+2,c);(p+3,d)] |-- p#UInt|->v.
Proof.
 intros p v a b c d Hp Hv Hmerge. cbn[c17_byte_assert].
 unfold store_uint,store_4byte. Exists a b c d. entailer!.
Qed.
Print Assumptions c17_byte_assert_app.
Print Assumptions c17_four_bytes_uint.
