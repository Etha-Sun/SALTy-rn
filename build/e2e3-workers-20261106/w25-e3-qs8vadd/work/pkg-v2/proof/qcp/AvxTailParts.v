(* Prefix characterisation of the three partial stores of the AVX2 tail (4/2/1 bytes) used by the loop invariants of the QCP unit. *)
Require Import ZArith List Lia.
Require Import LaneBase LaneLemmas AvxLists ElemBridge AvxBlocks AvxTail AvxKernelDefs.
Import ListNotations.
Open Scope Z_scope.

Ltac norm_flags2 := repeat match goal with
  | |- context[negb (Z.eqb (Z.land ?a ?b) 0)] =>
      let r := eval vm_compute in (negb (Z.eqb (Z.land a b) 0)) in
      change (negb (Z.eqb (Z.land a b) 0)) with r
  | |- context[Z.eqb (Z.land ?a ?b) 0] =>
      let r := eval vm_compute in (Z.eqb (Z.land a b) 0) in
      change (Z.eqb (Z.land a b) 0) with r
  | |- context[Z.to_nat (Z.land ?a ?b)] =>
      let r := eval vm_compute in (Z.to_nat (Z.land a b)) in
      change (Z.to_nat (Z.land a b)) with r
  end.

Lemma tail_parts_w : forall w0 w1 w2 w3 k,
  0 <= w0 < 2^32 -> 0 <= w1 < 2^32 -> 0 <= w2 < 2^32 -> 0 <= w3 < 2^32 -> 1 <= k <= 7 ->
  av_o1 [w0; w1; w2; w3] k = firstn (Z.to_nat (Z.land k 4)) (bytes_of_words [w0; w1; w2; w3]) /\
  av_o1 [w0; w1; w2; w3] k ++ av_o2 [w0; w1; w2; w3] k = firstn (Z.to_nat (Z.land k 6)) (bytes_of_words [w0; w1; w2; w3]) /\
  av_o1 [w0; w1; w2; w3] k ++ av_o2 [w0; w1; w2; w3] k ++ av_o3 [w0; w1; w2; w3] k = firstn (Z.to_nat k) (bytes_of_words [w0; w1; w2; w3]).
Proof.
  intros w0 w1 w2 w3 k H0 H1 H2 H3 Hk.
  destruct (lanes4 w0) as (a0&a1&a2&a3&E0). destruct (lanes4 w1) as (b0&b1&b2&b3&E1).
  assert (K : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  assert (S1 : forall x, 0 <= x < 2^32 -> lanes_of_word 8 4 (Z.shiftr x 16) = skipn 2 (lanes_of_word 8 4 x) ++ [0;0])
    by (intros; apply lanes_srl16; assumption).
  unfold av_o1, av_o2, av_o3, av_tv, av_tv4.
  destruct K as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; cbv zeta; norm_flags2; cbv iota;
    try rewrite srli64_32 by assumption;
    unfold avx_storeu_si32, avx_storeu_si16, avx_extract_epi8, bytes_of_words, lanes_of_words, avx_srli_epi32;
    replace (16 >? 31) with false by reflexivity;
    cbv iota;
    cbn [flat_map app firstn Z.to_nat Pos.to_nat Pos.iter_op nth map Nat.add Z.modulo Z.pos_div_eucl];
    rewrite ?(S1 w0 H0), ?(S1 w1 H1), ?E0, ?E1.
  all: repeat split; reflexivity.
Qed.
