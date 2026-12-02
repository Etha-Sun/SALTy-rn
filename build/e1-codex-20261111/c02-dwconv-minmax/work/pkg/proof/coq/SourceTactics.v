(* Reused from the old dwconv KernelSupport/NeonKernelMemorySupport and generic
   FastFrame. The only new steps apply the checked uniform-array bridge lemmas. *)
From Coq Require Import ZArith Lia List Strings.String.
From Dwconv Require Export SourceFacts FastFrame OutputBorrow.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma source_local_field_address : forall(v t f:string),
 eval_addr_expr(RE_addr_of(LE_arrow_field
  (RE_const(eval_addr_expr(RE_addr_of(LE_var v)))(FET_alias t))f))=
 eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of(LE_var v))f)).
Proof. intros;apply eval_addr_expr_congr;apply RE_addr_of_congr.
 apply LE_arrow_field_congr;[apply eval_addr|reflexivity]. Qed.
Ltac source_intro := lazymatch goal with
 | |- ?P |-- ?Q=>idtac | |- forall _,_=>intro;source_intro | _=>idtac end.
Ltac source_prepare := source_intro;
 cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *;
 rewrite ?sizeof_float,?sizeof_ptr in *;
 try change Arch64.ptr_size_Z with 8 in *;
 unfold dw_same in *;subst;
 rewrite ?source_local_field_address in *;
 rewrite ?Z.mul_0_l,?Z.mul_0_r,?Z.mul_1_l,?Z.mul_1_r,?Z.add_0_l,?Z.add_0_r,?Z.sub_0_r,?Z.sub_diag in *;
 try change(Z.land 1 1)with 1 in *;try change(Z.land 1 2)with 0 in *;
 try change(Z.land 2 1)with 0 in *;try change(Z.land 2 2)with 2 in *;
 try change(Z.land 3 1)with 1 in *;try change(Z.land 3 2)with 2 in *.
Ltac source_forget := repeat match goal with |-?P|--?Q=>
 multimatch Q with context[UIntArray.undef_full ?p ?n]=>
 multimatch P with context[UIntArray.full p n ?xs]=>
 sep_apply(UIntArray.full_to_undef_full p n xs)end end end.
Ltac source_simple_frame := source_forget;opaque_leaves;sepcon_assoc_change;fast_cancel.
Ltac source_frame := repeat progress rewrite <-logic_equiv_andp_assoc;
 first[solve[apply _derivable1_andp_intros;
 [unfold derivable1,andp,coq_prop,truep;intros;repeat first[assumption|split|reflexivity];lia
 |source_simple_frame]]|source_simple_frame|entailer!].
Ltac source_borrow := lazymatch goal with|-?A|--?B=>
 first[
 multimatch B with context[dw_data(dw_pop ?F ?p)]=>
 let H:=fresh "Hpresent"in assert(H:dw_present F p)by assumption;
 sep_apply(proj1(dw_data_pop F p H))end
 |multimatch B with context[dw_ptr_data(dw_ptr_pop ?P ?p)]=>
 let H:=fresh "Hpresent"in assert(H:dw_ptr_present P p)by assumption;
 sep_apply(proj1(dw_ptr_data_pop P p H))end
 |multimatch B with context[dw_ro_loan ?F ?p ?n]=>
 let Hn:=fresh in assert(Hn:0<=n)by lia;
 let Hw:=fresh in assert(Hw:dw_window F p n)by assumption;
 sep_apply(dw_ro_borrow F p n Hn Hw)end
 |multimatch B with context[dw_output_loan ?W ?O ?p ?n]=>
 let Hn:=fresh in assert(Hn:0<=n)by lia;
 let Hnd:=fresh in assert(Hnd:NoDup W)by(unfold dw_distinct in *;assumption);
 let Hw:=fresh in assert(Hw:dw_write_window W p n)by assumption;
 sep_apply(dw_output_borrow_undef W O p n Hnd Hn Hw)end]end.
Ltac source_return := lazymatch goal with|-?A|--?B=>
 first[
 multimatch A with context[dw_ro_loan ?F ?p ?n]=>
 sep_apply(dw_ro_return F p n)end
 |multimatch A with context[dw_output_loan ?W ?O ?p ?n]=>
 multimatch A with context[FloatArray.full p n ?xs]=>
 sep_apply(dw_output_return W O p n xs)end end
 |multimatch A with context[dw_data(dw_pop ?F ?p)]=>
 let H:=fresh in assert(H:dw_present F p)by assumption;
 sep_apply(proj2(dw_data_pop F p H))end
 |multimatch A with context[dw_ptr_data(dw_ptr_pop ?P ?p)]=>
 let H:=fresh in assert(H:dw_ptr_present P p)by assumption;
 sep_apply(proj2(dw_ptr_data_pop P p H))end]end.
Ltac source_finish := source_prepare;
 first[solve[source_frame]|solve[source_borrow;source_frame]|solve[source_return;source_frame]|entailer!].
Print Assumptions source_local_field_address.
