Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VclampAvx.AvxModel.
Require Import VclampAvx.AvxLemmas.
Require Import VclampAvx.AvxTail.
Require Import VclampAvx.AvxAuto.
Require Import VclampAvx.AvxU8.
Local Open Scope sac.
From VclampAvx Require Import bytes_u8_strategy_goal.
From VclampAvx Require Import bytes_u8_strategy_proof.
Require Import VclampAvx.kernel_goal_u8.
Section S.
Hypothesis Hsz : sizeof("__m256i") = 32.
Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_4 : xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_4.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_4; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_36 : xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_36.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_36; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_entail_wit_7_1 : xnn_u8_vclamp_ukernel__avx2_u128_entail_wit_7_1.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_entail_wit_7_1; left; intros.
prop_apply (UCharArray_full_range_pure L0 input_pre (batch_pre + 15)). Intros.
match goal with H : Forall _ L0 |- _ => pose proof (fun i => Znth_uchar_range L0 i H) as HL end.
match goal with |- context[UIntArray.full _ 4 ?V] => Exists V end.
entailer!.
all: try (rewrite sizeof_uchar in *).
all: try (rewrite Z.quot_1_r in *).
all: pose proof (land_bits16 batch ltac:(lia)) as LB.
all: assert (HQ : Z.quot batch_pre 128 = q) by (apply quot128_unique; lia).
all: try lia.
all: try (bchain_u HL lo hi).
all: try (rewrite b8u_el_MM by (rewrite HQ; lia)).
all: try (match goal with |- clampMM (Znth ?a ?LL 0) ?l ?h = clampMM (Znth ?b ?LL 0) ?l ?h => replace a with b by lia; reflexivity end).

replace (batch - 8 - 4 - 2) with 1 by lia.
replace batch with 15 by lia.
assert (HM : forall l1 l2, UCharArray.full output_pre (batch_pre - 15 + 8) l1 ** UCharArray.full (output + 8 * 1) (4 + 2) l2 |-- UCharArray.full output_pre (batch_pre - 15 + 8 + (4 + 2)) (l1 ++ l2)).
{ intros l1 l2. pose proof (merge_outu output_pre output (batch_pre - 15) 8 (4 + 2) l1 l2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite sizeof_uchar; lia)) as HMM. rewrite sizeof_uchar in HMM. exact HMM. }
sep_apply HM.
replace (batch_pre - 1) with (batch_pre - 15 + 8 + (4 + 2)) by lia.
rewrite (b8u_out_step lo hi batch_pre L0 (batch_pre - 15 + 8) (4 + 2)) by (try rewrite HQ; lia).
rewrite (b8u_out_step lo hi batch_pre L0 (batch_pre - 15) 8) by (try rewrite HQ; lia).
rewrite (vgen_app (fun i => clampMM (Znth (batch_pre - 15 + 8 + i) L0 0) lo hi) 4 2) by lia.
try rewrite <- !app_assoc.
try subst retval. try subst retval_2.
rewrite (store_clampMM128_u L0 lo hi _ HL ltac:(lia) ltac:(lia) 8 ltac:(lia)).
rewrite le32_bytes_u by (first [lia | eauto with ok4db]).
rewrite le16_bytes_u by (first [lia | eauto with ok4db]).
match goal with |- ?A |-- ?B =>
  match A with context[UCharArray.full output_pre _ ?l1] =>
  match B with context[UCharArray.full output_pre _ ?l2] =>
    replace l2 with l1
  end end end.
{ entailer!. }
repeat first [ reflexivity
  | match goal with |- vgen _ _ = vgen _ _ => apply vgen_ext; intros ? ?; bchain_u HL lo hi; match goal with |- clampMM (Znth ?a ?LL 0) ?l ?h = clampMM (Znth ?b ?LL 0) ?l ?h => replace a with b by lia; reflexivity end end
  | match goal with |- _ ++ _ = _ ++ _ => f_equal end ].
Show.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_9_pure : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_9_pure.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_9_pure; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
all: try (rewrite Hsz in *).
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits16 b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (match goal with H : ?x = ?y + ?q * sizeof(UCHAR) |- context[Z.quot (?x - ?y) sizeof(UCHAR)] => rewrite (idxQu x y q H) end).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UIntArray.full ?p ?n ?l |-- UIntArray.undef_full ?p ?n => apply (UIntArray.full_to_undef_full p n l) end).
all: try (match goal with |- UCharArray.undef_full ?p ?n |-- UCharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- UCharArray.full ?o ?b ?l2 ** UCharArray.full ?op ?K ?l1 |-- UCharArray.full ?op (?K + ?b) (?l1 ++ ?l2) => apply (merge2u op o K b l1 l2); [lia|lia|rewrite sizeof_uchar; lia] end).
all: try (match goal with |- UCharArray.full ?q ?b ?l2 ** (UCharArray.undef_full ?r ?n ** UCharArray.full ?p ?a ?l1) |-- UCharArray.undef_full ?r2 ?n ** UCharArray.full ?p (?a + ?b) (?l1 ++ ?l2) => apply (merge_adj_uu p q r r2 a b n l1 l2); lia end).
all: try (match goal with |- UCharArray.full ?q ?b ?l2 ** (UCharArray.undef_full ?r ?n ** UCharArray.full ?p ?a ?l1) |-- UCharArray.full ?p2 (?a + ?b) (?l1 ++ ?l2) ** UCharArray.undef_full ?r2 ?n => apply (merge_adj_uu2 p q r r2 a b n l1 l2); lia end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_34 : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_34.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_34; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
all: try (rewrite Hsz in *).
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits16 b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (match goal with H : ?x = ?y + ?q * sizeof(UCHAR) |- context[Z.quot (?x - ?y) sizeof(UCHAR)] => rewrite (idxQu x y q H) end).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UIntArray.full ?p ?n ?l |-- UIntArray.undef_full ?p ?n => apply (UIntArray.full_to_undef_full p n l) end).
all: try (match goal with |- UCharArray.undef_full ?p ?n |-- UCharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- UCharArray.full ?o ?b ?l2 ** UCharArray.full ?op ?K ?l1 |-- UCharArray.full ?op (?K + ?b) (?l1 ++ ?l2) => apply (merge2u op o K b l1 l2); [lia|lia|rewrite sizeof_uchar; lia] end).
all: try (match goal with |- UCharArray.full ?q ?b ?l2 ** (UCharArray.undef_full ?r ?n ** UCharArray.full ?p ?a ?l1) |-- UCharArray.undef_full ?r2 ?n ** UCharArray.full ?p (?a + ?b) (?l1 ++ ?l2) => apply (merge_adj_uu p q r r2 a b n l1 l2); lia end).
all: try (match goal with |- UCharArray.full ?q ?b ?l2 ** (UCharArray.undef_full ?r ?n ** UCharArray.full ?p ?a ?l1) |-- UCharArray.full ?p2 (?a + ?b) (?l1 ++ ?l2) ** UCharArray.undef_full ?r2 ?n => apply (merge_adj_uu2 p q r r2 a b n l1 l2); lia end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_59 : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_59.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_59, xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_59_aux; intros _; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
all: try (rewrite Hsz in *).
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits16 b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (match goal with H : ?x = ?y + ?q * sizeof(UCHAR) |- context[Z.quot (?x - ?y) sizeof(UCHAR)] => rewrite (idxQu x y q H) end).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UIntArray.full ?p ?n ?l |-- UIntArray.undef_full ?p ?n => apply (UIntArray.full_to_undef_full p n l) end).
all: try (match goal with |- UCharArray.undef_full ?p ?n |-- UCharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- UCharArray.full ?o ?b ?l2 ** UCharArray.full ?op ?K ?l1 |-- UCharArray.full ?op (?K + ?b) (?l1 ++ ?l2) => apply (merge2u op o K b l1 l2); [lia|lia|rewrite sizeof_uchar; lia] end).
all: try (match goal with |- UCharArray.full ?q ?b ?l2 ** (UCharArray.undef_full ?r ?n ** UCharArray.full ?p ?a ?l1) |-- UCharArray.undef_full ?r2 ?n ** UCharArray.full ?p (?a + ?b) (?l1 ++ ?l2) => apply (merge_adj_uu p q r r2 a b n l1 l2); lia end).
all: try (match goal with |- UCharArray.full ?q ?b ?l2 ** (UCharArray.undef_full ?r ?n ** UCharArray.full ?p ?a ?l1) |-- UCharArray.full ?p2 (?a + ?b) (?l1 ++ ?l2) ** UCharArray.undef_full ?r2 ?n => apply (merge_adj_uu2 p q r r2 a b n l1 l2); lia end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_80 : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_80.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_80; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
all: try (rewrite Hsz in *).
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits16 b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (match goal with H : ?x = ?y + ?q * sizeof(UCHAR) |- context[Z.quot (?x - ?y) sizeof(UCHAR)] => rewrite (idxQu x y q H) end).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UIntArray.full ?p ?n ?l |-- UIntArray.undef_full ?p ?n => apply (UIntArray.full_to_undef_full p n l) end).
all: try (match goal with |- UCharArray.undef_full ?p ?n |-- UCharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- UCharArray.full ?o ?b ?l2 ** UCharArray.full ?op ?K ?l1 |-- UCharArray.full ?op (?K + ?b) (?l1 ++ ?l2) => apply (merge2u op o K b l1 l2); [lia|lia|rewrite sizeof_uchar; lia] end).
all: try (match goal with |- UCharArray.full ?q ?b ?l2 ** (UCharArray.undef_full ?r ?n ** UCharArray.full ?p ?a ?l1) |-- UCharArray.undef_full ?r2 ?n ** UCharArray.full ?p (?a + ?b) (?l1 ++ ?l2) => apply (merge_adj_uu p q r r2 a b n l1 l2); lia end).
all: try (match goal with |- UCharArray.full ?q ?b ?l2 ** (UCharArray.undef_full ?r ?n ** UCharArray.full ?p ?a ?l1) |-- UCharArray.full ?p2 (?a + ?b) (?l1 ++ ?l2) ** UCharArray.undef_full ?r2 ?n => apply (merge_adj_uu2 p q r r2 a b n l1 l2); lia end).
all: try lia.

Qed.

End S.
