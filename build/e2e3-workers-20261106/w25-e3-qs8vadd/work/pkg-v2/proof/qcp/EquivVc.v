(* Tactics for the VCs of the equivalence unit (spec.c `equivalent`): range facts of typed stores and array lengths are
   extracted from the spatial side, then the pure goals are closed by arithmetic. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Require Export AvxVc EquivPost.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma sc_range : forall p v, p # Char |-> v |-- “ -128 <= v /\ v <= 127 ”.
Proof.
  intros p v. prop_apply (store_char_range p v). Intros_p Hr.
  unfold Byte.min_signed, Byte.max_signed, Byte.half_modulus, Byte.modulus in Hr.
  cbv [Byte.wordsize Byte.zwordsize] in Hr. simpl in Hr.
  unfold derivable1, coq_prop. intros s _. lia.
Qed.

Lemma ss_range : forall p v, p # Short |-> v |-- “ -32768 <= v /\ v <= 32767 ”.
Proof.
  intros p v. prop_apply (store_short_range p v). Intros_p Hr.
  unfold derivable1, coq_prop. intros s _. lia.
Qed.

Ltac eqfacts pa pb A B azp bzp omin omax ozp :=
  match goal with |- context[CharArray.full pa ?n A] => prop_apply (CharArray.full_Zlength pa n A) end; Intros_p HA;
  match goal with |- context[CharArray.full pb ?n B] => prop_apply (CharArray.full_Zlength pb n B) end; Intros_p HB;
  match goal with |- context[?p # Char |-> azp] => prop_apply (sc_range p azp) end; Intros_p Hr1;
  match goal with |- context[?p # Char |-> bzp] => prop_apply (sc_range p bzp) end; Intros_p Hr2;
  match goal with |- context[?p # Char |-> omin] => prop_apply (sc_range p omin) end; Intros_p Hr3;
  match goal with |- context[?p # Char |-> omax] => prop_apply (sc_range p omax) end; Intros_p Hr4;
  match goal with |- context[?p # Short |-> ozp] => prop_apply (ss_range p ozp) end; Intros_p Hr5.

Lemma quot8 : forall b, 0 <= b -> (b + 7) ÷ 8 = (b + 7) / 8.
Proof. intros b H. apply Z.quot_div_nonneg; lia. Qed.

Lemma div8_facts : forall b, 0 <= b -> b <= 8 * ((b + 7) / 8) /\ 8 * ((b + 7) / 8) < b + 8.
Proof.
  intros b H. pose proof (Z.div_mod (b + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (b + 7) 8 ltac:(lia)). lia.
Qed.

Ltac eqarith b :=
  pose proof (div8_facts b ltac:(lia)); first [ lia | (rewrite ?quot8 in * by lia; lia) ].

Ltac eqpure b := (repeat (apply _derivable1_andp_intros));
  (apply dump_pure; rfhyps; rewrite ?sz_char, ?Z.rem_1_r in *; first [ eqarith b | rpure ]).

Require Import NeonArrays AvxKernelDefs.

Lemma eq_ret_pure : forall azp bzp bias am bm sh ozp omin omax (A B : list Z) n,
  0 < n -> -128 <= azp <= 127 -> -128 <= bzp <= 127 -> -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  12 <= sh <= 30 -> -2097152 <= am <= 2097152 -> -2097152 <= bm <= 2097152 ->
  bias = Z.shiftl 1 (sh - 1) - am * azp - bm * bzp -> -32768 <= ozp <= 32767 ->
  Zlength A = 8 * ((n + 7) ÷ 8) -> Zlength B = 8 * ((n + 7) ÷ 8) ->
  (forall i, 0 <= i < 8 * ((n + 7) ÷ 8) -> -128 <= Znth i A 0 <= 127) ->
  (forall i, 0 <= i < 8 * ((n + 7) ÷ 8) -> -128 <= Znth i B 0 <= 127) ->
  nl_vadd azp bzp am bm sh ozp omin omax (sublist 0 n A) (sublist 0 n B) =
  av_vadd bias am bm sh ozp omin omax (sublist 0 n A) (sublist 0 n B).
Proof.
  intros azp bzp bias am bm sh ozp omin omax A B n Hn H1 H2 H3 H4 H5 H6 H7 Hb H8 HA HB FA FB.
  rewrite quot8 in * by lia.
  pose proof (div8_facts n ltac:(lia)) as D.
  rewrite Z.shiftl_1_l in Hb.
  eapply (kernel_post_eq azp bzp bias am bm sh ozp omin omax A B n ((n + 7) / 8)); try lia; auto.
Qed.

Lemma bias_bounds : forall sh am azp bm bzp,
  12 <= sh <= 30 -> -2097152 <= am <= 2097152 -> -128 <= azp <= 127 -> -2097152 <= bm <= 2097152 -> -128 <= bzp <= 127 ->
  -2147483648 <= Z.shiftl 1 (sh - 1) - am * azp - bm * bzp <= 2147483647.
Proof.
  intros sh am azp bm bzp H1 H2 H3 H4 H5.
  rewrite Z.shiftl_1_l.
  assert (2 ^ (sh - 1) <= 2 ^ 29) by (apply Z.pow_le_mono_r; lia).
  assert (-268435456 <= am * azp <= 268435456) by nia.
  assert (-268435456 <= bm * bzp <= 268435456) by nia.
  assert (0 < 2 ^ (sh - 1)) by (apply Z.pow_pos_nonneg; lia).
  change (2 ^ 29) with 536870912 in *. lia.
Qed.

Ltac eqbound sh am azp bm bzp :=
  pose proof (bias_bounds sh am azp bm bzp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); lia.

Ltac eqlen b := try (replace (((b + 7) ÷ 8) * 8) with (8 * ((b + 7) ÷ 8)) by lia).

Ltac eqpeel b sh am azp bm bzp :=
  lazymatch goal with
  | |- _ |-- “ _ ” => apply dump_pure; rfhyps; rewrite ?sz_char, ?Z.rem_1_r in *;
      first [ eqarith b | eqbound sh am azp bm bzp | rpure ]
  | |- _ |-- _ && _ => apply _derivable1_andp_intros; [ eqpeel b sh am azp bm bzp | eqpeel b sh am azp bm bzp ]
  | |- _ => eqlen b; rsp ident:(output_pre)
  end.
