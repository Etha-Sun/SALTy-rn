(* Postcondition link of the equivalence unit: on the init image of the params and int8 inputs, the NEON kernel contract output
   nl_vadd (NeonArrays) and the AVX2 kernel contract output av_vadd (AvxKernelDefs) are the same byte list. *)
Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Import LaneBase NeonArrays ElemBridge NeonBlocks AvxBlocks AvxKernelDefs NeonKernel NeonRun AvxRun Equivalence.
Import ListNotations.
Open Scope Z_scope.

Lemma sublist0_firstn : forall (n : Z) (l : list Z), sublist 0 n l = firstn (Z.to_nat n) l.
Proof. intros n l. unfold sublist. reflexivity. Qed.

Theorem kernel_post_eq : forall azp bzp bias am bm sh ozp omin omax (A B : list Z) n kk,
  -128 <= azp <= 127 -> -128 <= bzp <= 127 -> -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  12 <= sh <= 30 -> -2097152 <= am <= 2097152 -> -2097152 <= bm <= 2097152 ->
  bias = 2^(sh - 1) - am * azp - bm * bzp -> -32768 <= ozp <= 32767 ->
  0 < n -> Zlength A = 8 * kk -> Zlength B = 8 * kk -> n <= 8 * kk -> 8 * kk < n + 8 ->
  (forall i, 0 <= i < 8 * kk -> -128 <= Znth i A 0 <= 127) -> (forall i, 0 <= i < 8 * kk -> -128 <= Znth i B 0 <= 127) ->
  nl_vadd azp bzp am bm sh ozp omin omax (sublist 0 n A) (sublist 0 n B) =
  av_vadd bias am bm sh ozp omin omax (sublist 0 n A) (sublist 0 n B).
Proof.
  intros azp bzp bias am bm sh ozp omin omax A B n kk H1 H2 H3 H4 H5 H6 H7 Hb H8 Hn HA HB Hn1 Hn2 FA FB.
  set (p := {| p_azp := azp; p_bzp := bzp; p_bias := bias; p_am := am; p_bm := bm; p_shift := sh;
               p_ozp := ozp; p_omin := omin; p_omax := omax |}).
  assert (Hi : init_image p).
  { unfold init_image, p; simpl. repeat split; try lia. all: first [ (apply Z.abs_le; split; lia) | lia ]. }
  assert (Hnp : neon_params_ok p).
  { unfold neon_params_ok, NeonBlocks.i8, p; simpl in *. split; [exact Hi|]. repeat split; lia. }
  assert (LA : (Z.to_nat n <= length A)%nat) by (rewrite Zlength_correct in HA; lia).
  assert (LB : (Z.to_nat n <= length B)%nat) by (rewrite Zlength_correct in HB; lia).
  assert (Fa : Forall AvxBlocks.i8 (firstn (Z.to_nat n) A)).
  { apply forall_i8_firstn; [|exact LA]. intros i Hi'. apply FA. lia. }
  assert (Fb : Forall AvxBlocks.i8 (firstn (Z.to_nat n) B)).
  { apply forall_i8_firstn; [|exact LB]. intros i Hi'. apply FB. lia. }
  rewrite (nl_vadd_firstn azp bzp bias am bm sh ozp omin omax A B n) by
    first [ lia | (unfold i8z; lia) | (intros i Hi'; apply FA; lia) | (intros i Hi'; apply FB; lia) | (rewrite HA; lia) | (rewrite HB; lia) ].
  rewrite !sublist0_firstn.
  unfold av_vadd.
  rewrite <- !NeonRun.map2_firstn.
  fold p.
  apply map2_ext_i8; [|exact Fa|exact Fb].
  intros x y Hx Hy.
  assert (Hap : AvxBlocks.avx_params_ok p).
  { unfold AvxBlocks.avx_params_ok, AvxBlocks.i8, p; simpl in *. repeat split; lia. }
  destruct Hap as (A1 & A2 & A3 & A4).
  rewrite (neon_lane_ok p x y Hnp Hx Hy).
  transitivity (avx_lane p x y).
  - rewrite (avx_lane_ok p x y A1 A2 A3 A4). apply neon_avx_elem_eq; assumption.
  - unfold avx_lane, avx_sr, p, av_params; simpl; reflexivity.
Qed.

Print Assumptions kernel_post_eq.
