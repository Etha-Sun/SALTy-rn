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
Local Open Scope sac.
From VclampAvx Require Import bytes_s8_strategy_goal.
From VclampAvx Require Import bytes_s8_strategy_proof.
Require Import VclampAvx.kernel_goal_s8.
Section S.
Hypothesis Hsz : sizeof("__m256i") = 32.
Lemma proof_of_xnn_s8_vclamp_ukernel__avx2_u128_safety_wit_1 : xnn_s8_vclamp_ukernel__avx2_u128_safety_wit_1.
Proof using Hsz.
unfold xnn_s8_vclamp_ukernel__avx2_u128_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_char; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__avx2_u128_safety_wit_33 : xnn_s8_vclamp_ukernel__avx2_u128_safety_wit_33.
Proof using Hsz.
unfold xnn_s8_vclamp_ukernel__avx2_u128_safety_wit_33; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_char; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__avx2_u128_entail_wit_5 : xnn_s8_vclamp_ukernel__avx2_u128_entail_wit_5.
Proof using Hsz.
unfold xnn_s8_vclamp_ukernel__avx2_u128_entail_wit_5; left; intros.
prop_apply (CharArray_full_range_pure L0 input_pre (batch_pre + 15)). Intros.
match goal with H : Forall _ L0 |- _ => pose proof (fun i => Znth_char_range L0 i H) as HL end.
Exists (k_2 + 1). Exists q_2.
entailer!.
all: try (rewrite sizeof_char in *).
all: try (rewrite Z.quot_1_r in *).
all: try lia.
assert (HQ : Z.quot batch_pre 128 = q_2) by (apply quot128_unique; lia).
replace (128 * q_2 + 32 * (k_2 + 1)) with (128 * q_2 + 32 * k_2 + 32) by lia.
rewrite (b8s_out_step_mM lo hi batch_pre L0 (128 * q_2 + 32 * k_2) 32) by (try rewrite HQ; lia).
rewrite (store_clampmM256_s L0 lo hi _ HL ltac:(lia) ltac:(lia) 32 ltac:(lia)).
replace (batch - 32) with (batch_pre - 128 * q_2 - 32 * k_2 - 32) by lia.
match goal with |- ?A |-- ?B =>
  match A with context[CharArray.full output_pre _ ?X] =>
  match B with context[CharArray.full output_pre _ ?Y] =>
    assert (EL : X = Y)
  end end end.
{ f_equal. apply vgen_ext; intros k Hk; cbv beta;
  match goal with |- clampmM (Znth ?a ?LL 0) ?l ?h = clampmM (Znth ?b ?LL 0) ?l ?h => replace a with b by lia; reflexivity end. }
rewrite EL.
entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_7 : xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_7.
Proof using Hsz.
unfold xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_7, xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_7_aux; intros _; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_char in *); try (rewrite Z.quot_1_r in *); entailer!) ].
all: try (rewrite Hsz in *).
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits16 b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (match goal with H : ?x = ?y + ?q * sizeof(CHAR) |- context[Z.quot (?x - ?y) sizeof(CHAR)] => rewrite (idxQ x y q H) end).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- UIntArray.full ?p ?n ?l |-- UIntArray.undef_full ?p ?n => apply (UIntArray.full_to_undef_full p n l) end).
all: try (match goal with |- CharArray.undef_full ?p ?n |-- CharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- CharArray.full ?o ?b ?l2 ** CharArray.full ?op ?K ?l1 |-- CharArray.full ?op (?K + ?b) (?l1 ++ ?l2) => apply (merge2 op o K b l1 l2); [lia|lia|rewrite sizeof_char; lia] end).
all: try (match goal with |- CharArray.full ?q ?b ?l2 ** (CharArray.undef_full ?r ?n ** CharArray.full ?p ?a ?l1) |-- CharArray.undef_full ?r2 ?n ** CharArray.full ?p (?a + ?b) (?l1 ++ ?l2) => apply (merge_adj_u p q r r2 a b n l1 l2); lia end).
all: try (match goal with |- CharArray.full ?q ?b ?l2 ** (CharArray.undef_full ?r ?n ** CharArray.full ?p ?a ?l1) |-- CharArray.full ?p2 (?a + ?b) (?l1 ++ ?l2) ** CharArray.undef_full ?r2 ?n => apply (merge_adj_u2 p q r r2 a b n l1 l2); lia end).
all: try lia.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_31 : xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_31.
Proof using Hsz.
unfold xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_31, xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_31_aux; intros _; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_char in *); try (rewrite Z.quot_1_r in *); entailer!) ].
all: try (rewrite Hsz in *).
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits16 b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (match goal with H : ?x = ?y + ?q * sizeof(CHAR) |- context[Z.quot (?x - ?y) sizeof(CHAR)] => rewrite (idxQ x y q H) end).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- UIntArray.full ?p ?n ?l |-- UIntArray.undef_full ?p ?n => apply (UIntArray.full_to_undef_full p n l) end).
all: try (match goal with |- CharArray.undef_full ?p ?n |-- CharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- CharArray.full ?o ?b ?l2 ** CharArray.full ?op ?K ?l1 |-- CharArray.full ?op (?K + ?b) (?l1 ++ ?l2) => apply (merge2 op o K b l1 l2); [lia|lia|rewrite sizeof_char; lia] end).
all: try (match goal with |- CharArray.full ?q ?b ?l2 ** (CharArray.undef_full ?r ?n ** CharArray.full ?p ?a ?l1) |-- CharArray.undef_full ?r2 ?n ** CharArray.full ?p (?a + ?b) (?l1 ++ ?l2) => apply (merge_adj_u p q r r2 a b n l1 l2); lia end).
all: try (match goal with |- CharArray.full ?q ?b ?l2 ** (CharArray.undef_full ?r ?n ** CharArray.full ?p ?a ?l1) |-- CharArray.full ?p2 (?a + ?b) (?l1 ++ ?l2) ** CharArray.undef_full ?r2 ?n => apply (merge_adj_u2 p q r r2 a b n l1 l2); lia end).
all: try lia.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_57 : xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_57.
Proof using Hsz.
unfold xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_57; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_char in *); try (rewrite Z.quot_1_r in *); entailer!) ].
all: try (rewrite Hsz in *).
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits16 b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (match goal with H : ?x = ?y + ?q * sizeof(CHAR) |- context[Z.quot (?x - ?y) sizeof(CHAR)] => rewrite (idxQ x y q H) end).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- UIntArray.full ?p ?n ?l |-- UIntArray.undef_full ?p ?n => apply (UIntArray.full_to_undef_full p n l) end).
all: try (match goal with |- CharArray.undef_full ?p ?n |-- CharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- CharArray.full ?o ?b ?l2 ** CharArray.full ?op ?K ?l1 |-- CharArray.full ?op (?K + ?b) (?l1 ++ ?l2) => apply (merge2 op o K b l1 l2); [lia|lia|rewrite sizeof_char; lia] end).
all: try (match goal with |- CharArray.full ?q ?b ?l2 ** (CharArray.undef_full ?r ?n ** CharArray.full ?p ?a ?l1) |-- CharArray.undef_full ?r2 ?n ** CharArray.full ?p (?a + ?b) (?l1 ++ ?l2) => apply (merge_adj_u p q r r2 a b n l1 l2); lia end).
all: try (match goal with |- CharArray.full ?q ?b ?l2 ** (CharArray.undef_full ?r ?n ** CharArray.full ?p ?a ?l1) |-- CharArray.full ?p2 (?a + ?b) (?l1 ++ ?l2) ** CharArray.undef_full ?r2 ?n => apply (merge_adj_u2 p q r r2 a b n l1 l2); lia end).
all: try lia.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_77 : xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_77.
Proof using Hsz.
unfold xnn_s8_vclamp_ukernel__avx2_u128_partial_solve_wit_77; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_char in *); try (rewrite Z.quot_1_r in *); entailer!) ].
all: try (rewrite Hsz in *).
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits16 b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (match goal with H : ?x = ?y + ?q * sizeof(CHAR) |- context[Z.quot (?x - ?y) sizeof(CHAR)] => rewrite (idxQ x y q H) end).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- UIntArray.full ?p ?n ?l |-- UIntArray.undef_full ?p ?n => apply (UIntArray.full_to_undef_full p n l) end).
all: try (match goal with |- CharArray.undef_full ?p ?n |-- CharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- CharArray.full ?o ?b ?l2 ** CharArray.full ?op ?K ?l1 |-- CharArray.full ?op (?K + ?b) (?l1 ++ ?l2) => apply (merge2 op o K b l1 l2); [lia|lia|rewrite sizeof_char; lia] end).
all: try (match goal with |- CharArray.full ?q ?b ?l2 ** (CharArray.undef_full ?r ?n ** CharArray.full ?p ?a ?l1) |-- CharArray.undef_full ?r2 ?n ** CharArray.full ?p (?a + ?b) (?l1 ++ ?l2) => apply (merge_adj_u p q r r2 a b n l1 l2); lia end).
all: try (match goal with |- CharArray.full ?q ?b ?l2 ** (CharArray.undef_full ?r ?n ** CharArray.full ?p ?a ?l1) |-- CharArray.full ?p2 (?a + ?b) (?l1 ++ ?l2) ** CharArray.undef_full ?r2 ?n => apply (merge_adj_u2 p q r r2 a b n l1 l2); lia end).
all: try lia.

Qed.

End S.
