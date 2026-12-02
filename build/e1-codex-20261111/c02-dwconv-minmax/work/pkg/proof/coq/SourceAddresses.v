From Coq Require Import ZArith Lia Ring.
From Dwconv Require Export SourceFacts.
Local Open Scope Z_scope.
Lemma dw_unsigned64 : forall x, unsigned_last_nbits x 64=word64 x.
Proof. intros x. pose proof(unsigned_Lastnbits_mod_correct x 64 ltac:(lia))as H.
 pose proof(unsigned_Lastnbits_range x 64 ltac:(lia))as Hr.
 change(2^64)with 18446744073709551616 in H,Hr.
 rewrite (Z.mod_small (unsigned_last_nbits x 64) 18446744073709551616 Hr) in H. exact(eq_sym H). Qed.
Lemma dw_word64_add : forall x y,
 word64(word64 x+word64 y)=word64(x+y).
Proof. intros;unfold word64. symmetry;apply Z.add_mod;lia. Qed.
Lemma dw_word64_add_l : forall x y, word64(word64 x+y)=word64(x+y).
Proof. intros;unfold word64. rewrite Z.add_mod by lia.
 rewrite Z.mod_mod by lia. symmetry;apply Z.add_mod;lia. Qed.
Lemma dw_word64_add_r : forall x y, word64(x+word64 y)=word64(x+y).
Proof. intros. rewrite Z.add_comm,dw_word64_add_l,Z.add_comm. reflexivity. Qed.
Lemma dw_word64_idem : forall x, word64(word64 x)=word64 x.
Proof. intros;unfold word64;apply Z.mod_mod;lia. Qed.
Lemma dw_address_next : forall base step p, 0<=p ->
 word64(word64(address_at base step p)+word64 step)=address_at base step(p+1).
Proof.
 intros base step p Hp. rewrite dw_word64_add. unfold address_at.
 assert(Hnext:(p+1=?0)=false)by(apply Z.eqb_neq;lia). rewrite Hnext.
 destruct(Z.eqb_spec p 0)as[->|Hnz].
 - f_equal;ring.
 - rewrite dw_word64_add_l. f_equal;ring.
Qed.
Lemma dw_address_mod : forall base step p,
 word64(address_at base step p)=word64(base+p*step).
Proof. intros. unfold address_at. destruct(Z.eqb_spec p 0)as[->|Hn].
 - f_equal;ring.
 - apply dw_word64_idem.
Qed.
Lemma dw_input_row_offset : forall P D pixel tap,
 dw_ptr_get P (dw_table D pixel+8*tap)<>dw_zero_ptr D ->
 word64(word64(dw_ptr_get P (dw_table D pixel+8*tap))+dw_offset_at D pixel)=
 dw_input_row P D pixel tap.
Proof.
 intros P D pixel tap Hn. unfold dw_input_row,input_row,dw_table,dw_offset_at,dw_zero_ptr in *.
 destruct(Z.eqb_spec(dw_ptr_get P(address_at(table D)(table_stride D)pixel+8*tap))(zero D));[contradiction|].
 rewrite dw_word64_add_l.
 rewrite <-(dw_word64_add_r (dw_ptr_get P(address_at(table D)(table_stride D)pixel+8*tap))
  (address_at(input_offset D)(input_pixel_stride D)pixel)).
 rewrite dw_address_mod. reflexivity.
Qed.
Lemma dw_valid_pointer : forall F P W D pixel t,
 dw_valid F P W D -> 0<=pixel<dw_width D -> 0<=t<3 ->
 dw_ptr_present P(dw_table D pixel+8*t) /\ dw_ptr_get P(dw_table D pixel+8*t)<>0.
Proof. intros F P W D pixel t Hv Hp Ht.
 pose proof(dw_valid_pixel F P W D pixel Hv Hp)as[[Ha[Hn Htab]][Hrow _]].
 split;[apply Htab;exact Ht|exact(proj1(Hrow t Ht))]. Qed.
Print Assumptions dw_unsigned64.
Print Assumptions dw_address_next.
Print Assumptions dw_input_row_offset.
Lemma dw_table_next : forall D p, 0<=p ->
 word64(word64(dw_table D p)+word64(dw_input_stride D))=dw_table D(p+1).
Proof. intros;apply dw_address_next;assumption. Qed.
Lemma dw_input_row_offset0 : forall P D pixel,
 dw_ptr_get P (dw_table D pixel)<>dw_zero_ptr D ->
 word64(word64(dw_ptr_get P(dw_table D pixel))+dw_offset_at D pixel)=
 dw_input_row P D pixel 0.
Proof. intros. pose proof(dw_input_row_offset P D pixel 0)as H0.
 rewrite Z.mul_0_r,Z.add_0_r in H0. apply H0;assumption. Qed.
Lemma dw_input_row_zero : forall P D pixel tap,
 dw_ptr_get P(dw_table D pixel+8*tap)=dw_zero_ptr D ->
 dw_input_row P D pixel tap=dw_ptr_get P(dw_table D pixel+8*tap).
Proof. intros. unfold dw_input_row,input_row,dw_table,dw_zero_ptr in *.
 rewrite H,Z.eqb_refl. reflexivity. Qed.
