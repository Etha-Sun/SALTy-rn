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
Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_29 : xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_29.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_safety_wit_29; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_entail_wit_1 : xnn_u8_vclamp_ukernel__avx2_u128_entail_wit_1.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_entail_wit_1; left; intros; entailer!; rewrite sizeof_uchar; first [apply Z.mod_1_r | apply Z.rem_1_r].

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_4 : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_4.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_4, xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_4_aux; intros _; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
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

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_29 : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_29.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_29, xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_29_aux; intros _; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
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

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_53 : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_53.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_53, xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_53_aux; intros _; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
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

Lemma proof_of_xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_75_pure : xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_75_pure.
Proof using Hsz.
unfold xnn_u8_vclamp_ukernel__avx2_u128_partial_solve_wit_75_pure; try left; intros; try (unfold UndefStructPred__m256i; csimpl); try (unfold UndefStructPred__m128i; csimpl). first [ timeout 60 entailer! | (try (rewrite sizeof_uchar in *); try (rewrite Z.quot_1_r in *); entailer!) ].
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
