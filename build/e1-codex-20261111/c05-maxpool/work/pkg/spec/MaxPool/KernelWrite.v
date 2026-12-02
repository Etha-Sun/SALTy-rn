(* Exact writeback into the owned output map; untouched Some/None cells stay exact. *)
From Coq Require Import ZArith List Lia.
From MaxPool Require Import KernelBorrow OutputFacts WriteFacts MemoryWindows.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma mp_addr_pop_subset : forall W p q,In q(mp_addr_pop W p)->In q W.
Proof. induction W as[|r W IH];intros p q H;[contradiction|].
 cbn[mp_addr_pop]in H;destruct(Z.eqb p r).
 - right;exact H.
 - destruct H as[H|H];[left;exact H|right;apply(IH p q H)]. Qed.
Lemma mp_addr_pop_nodup : forall W p,NoDup W->NoDup(mp_addr_pop W p).
Proof. induction W as[|r W IH];intros p H;[constructor|].
 inversion H as[|? ? Hnot Hnd];subst;cbn[mp_addr_pop].
 destruct(Z.eqb p r);[exact Hnd|constructor;[|apply IH;exact Hnd]].
 intro Hin;apply Hnot;apply(mp_addr_pop_subset _ _ _ Hin). Qed.
Lemma mp_addr_pop_window_subset : forall n W p q,
 In q(mp_addr_pop_window W p n)->In q W.
Proof. induction n;intros;[exact H|].
 cbn[mp_addr_pop_window]in H;apply mp_addr_pop_subset with(p:=p).
 eapply IHn;exact H. Qed.
Lemma mp_addr_pop_window_nodup : forall n W p,NoDup W->NoDup(mp_addr_pop_window W p n).
Proof. induction n;intros;[exact H|].
 cbn[mp_addr_pop_window];apply IHn;apply mp_addr_pop_nodup;exact H. Qed.
Lemma mp_addr_pop_window_removed : forall n W p i,
 NoDup W->0<=i<Z.of_nat n ->~In(p+4*i)(mp_addr_pop_window W p n).
Proof.
 induction n;intros W p i Hnd Hi;[lia|].
 cbn[mp_addr_pop_window];destruct(Z.eq_dec i 0)as[Heq|Hneq].
 - subst i;rewrite Z.mul_0_r,Z.add_0_r;intro Hin.
   apply(mp_addr_pop_excludes W p Hnd).
   apply(mp_addr_pop_window_subset n _ _ _ Hin).
 - replace(p+4*i)with(p+4+4*(i-1))by ring.
   apply IHn;[apply mp_addr_pop_nodup;exact Hnd|rewrite Nat2Z.inj_succ in Hi;lia].
Qed.
Lemma mp_out_write_window_frame : forall n W O p value,
 NoDup W->
 mp_out(mp_addr_pop_window W p n)(mp_write_n O p n value)=mp_out(mp_addr_pop_window W p n)O.
Proof.
 intros n W O p value Hnd;apply mp_out_ext;intros q Hq.
 apply mp_write_n_outside;intros i Hi E.
 apply(mp_addr_pop_window_removed n W p i Hnd Hi);rewrite <-E;exact Hq.
Qed.
Lemma mp_ovalues_n_nth : forall n O p j d,
 (j<n)%nat ->nth j(mp_ovalues_n O p n)d=O(p+4*Z.of_nat j).
Proof.
 induction n;intros O p j d Hj;[lia|].
 destruct j;cbn[mp_ovalues_n List.nth].
 - rewrite Z.mul_0_r,Z.add_0_r;reflexivity.
 - rewrite IHn by lia;rewrite Nat2Z.inj_succ;f_equal;lia.
Qed.
Lemma mp_ovalues_n_Znth : forall n O p j d,
 0<=j<Z.of_nat n ->Znth j(mp_ovalues_n O p n)d=O(p+4*j).
Proof.
 intros n O p j d Hj;unfold Znth.
 rewrite mp_ovalues_n_nth by(apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;lia).
 rewrite Z2Nat.id by lia;reflexivity.
Qed.
Lemma mp_ovalues_written : forall n O p value,
 mp_ovalues_n(mp_write_n O p n value)p n=
 map(@Some fp32)(vgen(Z.of_nat n)value).
Proof.
 intros;apply(proj2(list_eq_ext _ _ None));split.
 - rewrite mp_ovalues_n_length,Zlength_correct,List.length_map.
   rewrite <-Zlength_correct,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite mp_ovalues_n_length in Hj.
   rewrite mp_ovalues_n_Znth by exact Hj;rewrite mp_write_n_inside by exact Hj.
   unfold vgen;rewrite List.map_map.
   change(Some(value j)=Znth j(vgen(Z.of_nat n)(fun i=>Some(value i)))None).
   rewrite Znth_vgen by exact Hj;reflexivity.
Qed.
Lemma mp_option_cells_some : forall L p,
 mp_option_cells p(map(@Some fp32)L)=mp_float_cells p L.
Proof.
 intros L;induction L as[|a L IH].
 - intro p;reflexivity.
 - intro p;cbn[List.map mp_option_cells mp_option_cell mp_float_cells];rewrite IH;reflexivity.
Qed.
Lemma mp_out_window_writeback : forall n W O p value,
 NoDup W->mp_write_window W p(Z.of_nat n)->
 FloatArray.full p(Z.of_nat n)(vgen(Z.of_nat n)value)**
 mp_out(mp_addr_pop_window W p n)O |--mp_out W(mp_write_n O p n value).
Proof.
 intros n W O p value Hnd Hwin.
 pose proof(proj2(mp_out_window_cells n W(mp_write_n O p n value)p Hwin))as Hback.
 rewrite mp_out_write_window_frame in Hback by exact Hnd.
 rewrite mp_ovalues_written,mp_option_cells_some,mp_float_cells_full in Hback.
 rewrite Zlength_vgen in Hback by lia;exact Hback.
Qed.
Lemma mp_out_borrow_undef : forall n W O p,
 mp_write_window W p(Z.of_nat n)->
 mp_out W O |--FloatArray.undef_full p(Z.of_nat n)**mp_out(mp_addr_pop_window W p n)O.
Proof.
 intros n W O p Hwin;rewrite(mp_out_mixed_window n W O p Hwin).
 apply derivable1_sepcon_mono;[apply FloatArray.mixed_full_to_undef_full|apply derivable1_refl].
Qed.
Print Assumptions mp_addr_pop_subset.
Print Assumptions mp_addr_pop_nodup.
Print Assumptions mp_addr_pop_window_subset.
Print Assumptions mp_addr_pop_window_nodup.
Print Assumptions mp_addr_pop_window_removed.
Print Assumptions mp_out_write_window_frame.
Print Assumptions mp_ovalues_n_nth.
Print Assumptions mp_ovalues_n_Znth.
Print Assumptions mp_ovalues_written.
Print Assumptions mp_option_cells_some.
Print Assumptions mp_out_window_writeback.
Print Assumptions mp_out_borrow_undef.
