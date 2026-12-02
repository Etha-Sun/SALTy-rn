(* AVX2 tail: the partial stores (4/2/1 bytes, with srli between) emit the first k bytes of the 8-lane result. *)
Require Import ZArith List Lia.
Require Import LaneBase LaneLemmas AvxLists.
Import ListNotations.
Open Scope Z_scope.

Lemma lanes_srl16 : forall x, 0 <= x < 2^32 ->
  lanes_of_word 8 4 (Z.shiftr x 16) = skipn 2 (lanes_of_word 8 4 x) ++ [0;0].
Proof.
  intros x Hx. unfold lanes_of_word. rewrite Z.shiftr_div_pow2 by lia.
  simpl.
  rewrite !Z.div_div by (first [vm_compute; discriminate | vm_compute; reflexivity]).
  change (Z.pow_pos 2 8) with 256. change (Z.pow_pos 2 16) with 65536. change (Z.pow_pos 2 24) with 16777216.
  change (65536 * 1) with 65536. change (65536 * 256) with 16777216.
  change (65536 * 65536) with 4294967296. change (65536 * 16777216) with 1099511627776.
  assert (A : x / 4294967296 = 0) by (apply Z.div_small; change (2^32) with 4294967296 in Hx; lia).
  assert (B : x / 1099511627776 = 0) by (apply Z.div_small; change (2^32) with 4294967296 in Hx; lia).
  rewrite A, B. reflexivity.
Qed.

Lemma sh64 : forall lo hi, 0 <= lo < 2^32 -> 0 <= hi < 2^32 -> Z.shiftr (lo + 2^32 * hi) 32 = hi.
Proof.
  intros lo hi Hl Hh. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.mul_comm. rewrite Z.div_add by (apply Z.pow_nonzero; lia).
  rewrite (Z.div_small lo) by lia. lia.
Qed.

Lemma srli64_32 : forall w0 w1 w2 w3, 0 <= w0 < 2^32 -> 0 <= w1 < 2^32 -> 0 <= w2 < 2^32 -> 0 <= w3 < 2^32 ->
  avx_srli_epi64 [w0; w1; w2; w3] 32 = [w1; 0; w3; 0].
Proof.
  intros w0 w1 w2 w3 H0 H1 H2 H3. unfold avx_srli_epi64. cbn [nth].
  rewrite !sh64 by assumption. 
  assert (Z.shiftr w1 32 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
  assert (Z.shiftr w3 32 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
  rewrite H, H4. unfold uwrap. rewrite !Z.mod_small by lia. reflexivity.
Qed.


Definition avx_tail_bytes (v : list Z) (k : Z) : list Z :=
  let c4 := negb (Z.eqb (Z.land k 4) 0) in
  let c2 := negb (Z.eqb (Z.land k 2) 0) in
  let c1 := negb (Z.eqb (Z.land k 1) 0) in
  let o1 := if c4 then avx_storeu_si32 v else [] in
  let v1 := if c4 then avx_srli_epi64 v 32 else v in
  let o2 := if c2 then avx_storeu_si16 v1 else [] in
  let v2 := if c2 then avx_srli_epi32 v1 16 else v1 in
  let o3 := if c1 then [sgn 8 (avx_extract_epi8 v2 0)] else [] in
  o1 ++ o2 ++ o3.

Lemma lanes4 : forall x, exists a b c d, lanes_of_word 8 4 x = [a; b; c; d].
Proof. intros x. eexists _, _, _, _. reflexivity. Qed.

Ltac norm_flags := repeat match goal with
  | |- context[negb (Z.eqb (Z.land ?a ?b) 0)] =>
      let r := eval vm_compute in (negb (Z.eqb (Z.land a b) 0)) in
      change (negb (Z.eqb (Z.land a b) 0)) with r
  end.

Lemma avx_tail_bytes_ok : forall w0 w1 w2 w3 k,
  0 <= w0 < 2^32 -> 0 <= w1 < 2^32 -> 0 <= w2 < 2^32 -> 0 <= w3 < 2^32 -> 1 <= k <= 7 ->
  avx_tail_bytes [w0; w1; w2; w3] k = firstn (Z.to_nat k) (bytes_of_words [w0; w1; w2; w3]).
Proof.
  intros w0 w1 w2 w3 k H0 H1 H2 H3 Hk.
  destruct (lanes4 w0) as (a0&a1&a2&a3&E0). destruct (lanes4 w1) as (b0&b1&b2&b3&E1).
  assert (K : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  assert (S1 : forall x, 0 <= x < 2^32 -> lanes_of_word 8 4 (Z.shiftr x 16) = skipn 2 (lanes_of_word 8 4 x) ++ [0;0])
    by (intros; apply lanes_srl16; assumption).
  unfold avx_tail_bytes. cbv zeta.
  destruct K as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; norm_flags; cbv iota;
    try rewrite srli64_32 by assumption;
    unfold avx_storeu_si32, avx_storeu_si16, avx_extract_epi8, bytes_of_words, lanes_of_words, avx_srli_epi32;
    replace (16 >? 31) with false by reflexivity;
    cbv iota;
    cbn [flat_map app firstn Z.to_nat Pos.to_nat Pos.iter_op nth map Nat.add Z.modulo Z.pos_div_eucl];
    rewrite ?(S1 w0 H0), ?(S1 w1 H1), ?E0, ?E1.
  all: reflexivity.
Qed.
