From Coq Require Import ZArith List Lia String.
From compcert.lib Require Import Integers.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From Qs8Model Require Import KernelModel MemoryModel BorrowWindow ByteViews NeonPipeline NeonRead NeonStores ReadFacts.
From Qs8Model Require Import CommonAuto.
From Qs8Neon Require Import Auto ModelAuto.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac qs8_word_shape :=
 lazymatch goal with
 | |- Zlength(qs8_neon_words ?A ?B ?az ?bz ?sc ?oz ?lo ?hi)=8 => exact(qs8_neon_words_length A B az bz sc oz lo hi)
 | |- Forall _ (qs8_neon_words ?A ?B ?az ?bz ?sc ?oz ?lo ?hi) => exact(qs8_neon_words_range A B az bz sc oz lo hi)
 | |- Zlength(n_vext_s8 ?X ?Y ?s)=8 => exact(qs8_ext_length X Y s)
 | |- Forall _ (n_vext_s8 ?W ?W ?s) => apply(qs8_ext_range W s);[qs8_word_shape|qs8_word_shape|lia]
 end.
Lemma qs8_merge_neon_segment : forall MM pa pb az bz sc oz lo hi k s n m p q,
 0<=n ->0<=m ->q=p+n ->s=k+n ->
 CharArray.full p n(qs8_neon_segment MM pa pb az bz sc oz lo hi k n) **
 CharArray.full q m(qs8_neon_segment MM pa pb az bz sc oz lo hi s m) |--
 CharArray.full p(n+m)(qs8_neon_segment MM pa pb az bz sc oz lo hi k(n+m)).
Proof.
 intros. subst q s. sep_apply(qs8_array_merge p n m
 (qs8_neon_segment MM pa pb az bz sc oz lo hi k n)
 (qs8_neon_segment MM pa pb az bz sc oz lo hi(k+n)m) ltac:(lia) ltac:(lia)).
 rewrite qs8_neon_segment_app by lia. cancel.
Qed.
Ltac qs8_merge_neon :=
 multimatch goal with |- ?LH |-- _ =>
 multimatch LH with context[CharArray.full ?p ?n(qs8_neon_segment ?MM ?pa ?pb ?az ?bz ?sc ?oz ?lo ?hi ?k ?n)] =>
 multimatch LH with context[CharArray.full ?q ?m(qs8_neon_segment MM pa pb az bz sc oz lo hi ?s ?m)] =>
 sep_apply(qs8_merge_neon_segment MM pa pb az bz sc oz lo hi k s n m p q ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
 end end end.
Ltac qs8_flags :=
 repeat multimatch goal with Hl : (0 <= ?x), Hu : (?y <= 1) |- _ =>
 constr_eq x y;is_var x;
 let C:=fresh in assert(C:x=0\/x=1) by lia;clear Hl Hu;destruct C as [C|C];subst x
 end;
 cbn [Z.land] in *;try lia.
Ltac qs8_parameter_bounds :=
 repeat multimatch goal with |- ?LH |-- _ =>
 multimatch LH with context[?p # Char |-> ?v] =>
 tryif (match goal with H:(Byte.min_signed<=v<=Byte.max_signed) |- _ => idtac end)
 then fail else prop_apply(store_char_range p v);Intros
 end end;
 try(match goal with |- ?LH |-- _ => match LH with context[?p # Short |-> ?v] =>
 prop_apply(store_short_range p v);Intros end end).
Ltac qs8_num_pos p := lazymatch p with xH=>idtac | xO ?q=>qs8_num_pos q | xI ?q=>qs8_num_pos q end.
Ltac qs8_num_z n := lazymatch n with Z0=>idtac | Zpos ?p=>qs8_num_pos p | Zneg ?p=>qs8_num_pos p end.
Ltac qs8_closed_arithmetic := repeat multimatch goal with
 | |- context[Z.add ?a ?b] => qs8_num_z a;qs8_num_z b;let c:=eval vm_compute in(Z.add a b) in change(Z.add a b) with c
 | |- context[Z.sub ?a ?b] => qs8_num_z a;qs8_num_z b;let c:=eval vm_compute in(Z.sub a b) in change(Z.sub a b) with c
 | |- context[Z.mul ?a ?b] => qs8_num_z a;qs8_num_z b;let c:=eval vm_compute in(Z.mul a b) in change(Z.mul a b) with c
 end.
Lemma qs8_array_same : forall p n m A B,n=m ->A=B ->CharArray.full p n A |--CharArray.full p m B.
Proof. intros;subst;reflexivity. Qed.
Ltac qs8_neon_return :=
 intros;subst;c18_norm;subst;c18n_layout;qs8_parameter_bounds;
 replace Byte.min_signed with (-128) in * by reflexivity;
 replace Byte.max_signed with 127 in * by reflexivity;
 c18n_auto;qs8_flags;entailer!;qs8_resolve_relations;
 rewrite ?Z.quot_1_r,?Z.div_1_r in *;
 repeat match goal with |- context[?p+?k-?p]=>replace(p+k-p) with k by lia end;
 qs8_neon_word_fold;
 repeat match goal with |- ?LH |-- _ =>
 match LH with context[UCharArray.full ?p ?n ?L] =>sep_apply(unsigned_signed_array L p n) end end;
 repeat first [rewrite qs8_store32_prefix by qs8_word_shape | rewrite qs8_store16_prefix by qs8_word_shape | rewrite qs8_store8_prefix];
 repeat rewrite qs8_ext_slice by lia;
 repeat rewrite qs8_neon_read_output by(auto;lia);
 repeat rewrite qs8_neon_segment_slice by lia;
 repeat rewrite qs8_neon_model_slice by lia;
 repeat rewrite qs8_neon_model_all by lia;
 rewrite ?Z.sub_0_r;qs8_closed_arithmetic;
 rewrite ?CharArray.undef_full_empty;entailer!;
 repeat qs8_merge_neon;
 try (apply qs8_array_same;[lia|f_equal;lia]);
 try solve[rewrite qs8_neon_segment_app by lia;f_equal;lia];try solve[f_equal;lia].
Print Assumptions qs8_merge_neon_segment.
