(* Included after the generated unit-specific frame tactics. *)
From NeonLib Require Import NeonLib NeonLibFacts NeonLibLengths.
From VektoRvv Require Import RvvModel.
Require Import QuantizedModel ListFacts NeonArithmetic ByteBridge TailFacts.
Ltac cvt_array_eq :=
 first [ match goal with |-CharArray.undef_full ?p ?n |--CharArray.undef_full ?q ?m =>
           replace p with q by lia; replace n with m by lia;apply derivable1_refl end
       | match goal with |-UCharArray.undef_full ?p ?n |--UCharArray.undef_full ?q ?m =>
           replace p with q by lia; replace n with m by lia;apply derivable1_refl end
       | match goal with |-UShortArray.undef_full ?p ?n |--UShortArray.undef_full ?q ?m =>
           replace p with q by lia; replace n with m by lia;apply derivable1_refl end ].
Ltac cvt_sub :=
 repeat rewrite Z.sub_diag in *;
 repeat multimatch goal with
 | |-context[(?p+?a)-?p] => replace (p+a-p) with a in * by ring
 | H:context[(?p+?a)-?p] |- _ => replace (p+a-p) with a in * by ring
 | |-context[(?p+?a)-(?p+?b)] => replace (p+a-(p+b)) with (a-b) in * by ring
 | H:context[(?p+?a)-(?p+?b)] |- _ => replace (p+a-(p+b)) with (a-b) in * by ring
 end.

Ltac rvv_vector_values izp m ozp :=
 match goal with |-context[rv_vse_s8_list ?vl ?V] =>
  lazymatch V with context[rv_vle_s8_list vl ?W] =>
   let H:=fresh "VectorResult" in
   assert (H:rv_vse_s8_list vl V = cvt_values izp m ozp (sublist 0 vl W)) by
    (eapply rvv_out_correct;
     [rewrite Zlength_sublist by lia;lia |apply cvt_input_sublist; assumption|lia]);
   let HL:=fresh "WindowLength" in
   assert(HL:Zlength W=vl) by (rewrite Zlength_sublist by lia;lia);
   rewrite (sublist_complete W vl HL) in H;
   rewrite H
  end
 end.

Ltac rvv_merge p k vl A izp m ozp :=
 let HM:=fresh "WrittenMerge" in
 pose proof (CharArray.full_merge_to_full p k (k+vl)
  (cvt_values izp m ozp (sublist 0 k A))
  (cvt_values izp m ozp (sublist k (k+vl) A))) as HM;
 replace(k+vl-k) with vl in HM by lia;
 rewrite sizeof_char, Z.mul_1_r in HM;
 rewrite values_prefix_extend in HM by lia;
 fsep_apply HM; try solve[dump_pre_spatial;lia].

Ltac neon_tail_case b1 b2 b4 k :=
 first [ solve [lazymatch goal with |- ?P |-- (?A || ?B) => fail | _=>idtac end; Exists b1 b2 b4 k;
 lazymatch goal with |- ?P |-- ?Q => lazymatch Q with
 | context[“ (0=4) ”] => fail
 | context[“ (4=0) ”] => fail
 | context[“ (0=2) ”] => fail
 | context[“ (2=0) ”] => fail
 | context[“ (0=1) ”] => fail
 | context[“ (1=0) ”] => fail
 | _ => idtac end end;
 cvt_abs; entailer_with ltac:(first[reflexivity|assumption|lia]); try lia]
       | rewrite <-derivable1_orp_intros1; neon_tail_case b1 b2 b4 k
       | rewrite <-derivable1_orp_intros2; neon_tail_case b1 b2 b4 k ].

Ltac neon_pattern := first [apply narrow_patterns | apply ext_patterns; [neon_length|neon_pattern|lia] ]
with neon_length := try unfold neon_values; first [rewrite Zlength_n_vqmovn_s16;reflexivity |rewrite Zlength_n_vext_s8;reflexivity].
Ltac neon_tail_values :=
 repeat rewrite tail32_signed by first [neon_length|neon_pattern];
 repeat rewrite tail16_signed by first [neon_length|neon_pattern];
 repeat rewrite tail8_signed by neon_length;
 repeat rewrite ext_store_slice by (try neon_length;lia).

