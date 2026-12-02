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
Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_31 : xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_31.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_31; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_entail_wit_3 : xnn_u8_vclamp_ukernel__avx2_u128_entail_wit_3.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_entail_wit_3; left; intros.
prop_apply (UCharArray_full_range_pure L0 input_pre (batch_pre + 15)). Intros.
match goal with H : Forall _ L0 |- _ => pose proof (fun i => Znth_uchar_range L0 i H) as HL end.
Exists (q_2 + 1).
entailer!.
all: try (rewrite sizeof_uchar in *).
all: try (rewrite Z.quot_1_r in *).
all: try lia.
pose proof (quot128_bounds batch_pre ltac:(lia)) as HQB.
assert (HM : forall l1 l2, UCharArray.full output_pre (128 * q_2 + 32) l1 ** UCharArray.full (output + 32 * 1) (32 + 32 + 32) l2 |-- UCharArray.full output_pre (128 * q_2 + 32 + (32 + 32 + 32)) (l1 ++ l2)).
{ intros l1 l2. pose proof (merge_outu output_pre output (128 * q_2) 32 (32 + 32 + 32) l1 l2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite sizeof_uchar; lia)) as HMM. rewrite sizeof_uchar in HMM. exact HMM. }
sep_apply HM.
replace (128 * q_2 + 32 + (32 + 32 + 32)) with (128 * q_2 + 128) by lia.
replace (128 * (q_2 + 1)) with (128 * q_2 + 128) by lia.
rewrite (b8u_out_step lo hi batch_pre L0 (128 * q_2) 128) by lia.
repeat rewrite (store_clampMM256_u L0 lo hi _ HL ltac:(lia) ltac:(lia) 32 ltac:(lia)).
replace (batch - 128) with (batch_pre - 128 * q_2 - 32 - 32 - 32 - 32) by lia.
replace (output + 128 * 1) with (output + (32 + 32 + 32 + 32) * 1) by lia.
rewrite <- !app_assoc.
match goal with |- ?A |-- ?B =>
  match A with context[UCharArray.full output_pre _ ?X] =>
  match B with context[UCharArray.full output_pre _ ?Y] =>
    assert (EL : X = Y)
  end end end.
{ f_equal. apply vgen_concat4; intros k Hk; cbv beta;
  match goal with |- clampMM (Znth ?a ?LL 0) ?l ?h = clampMM (Znth ?b ?LL 0) ?l ?h => replace a with b by lia; reflexivity end. }
rewrite EL.
entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_6 : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_6.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_6; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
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

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_30 : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_30.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_30, xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_30_aux; intros _; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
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

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_55 : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_55.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_55; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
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

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_76_pure : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_76_pure.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_76_pure; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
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
