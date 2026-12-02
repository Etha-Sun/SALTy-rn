Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From AvxL Require Import AvxModel AvxLists AvxStructModel.
From LutSpec Require Import LutSpec.
From AvxP Require Import LutAvx AvxChain AvxVec.
From AvxStrat Require Import avx2_strategy_goal avx2_strategy_proof mod1_strategy_goal mod1_strategy_proof.
From AvxU Require Import avx_kernel_exp_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac q2d := repeat match goal with
  | |- context [Z.quot ?a ?b] => rewrite (Z.quot_div_nonneg a b) by lia
  | |- context [Z.rem ?a ?b] => rewrite (Z.rem_mod_nonneg a b) by lia
  | H : context [Z.quot ?a ?b] |- _ => rewrite (Z.quot_div_nonneg a b) in H by lia
  | H : context [Z.rem ?a ?b] |- _ => rewrite (Z.rem_mod_nonneg a b) in H by lia end.
Lemma rem0 : forall a b, b <> 0 -> (Z.rem a b = 0 <-> a mod b = 0).
Proof. intros; rewrite Z.rem_divide, Z.mod_divide; tauto. Qed.
Ltac r0 := repeat match goal with
  | |- context [Z.rem ?a ?b = 0] => rewrite (rem0 a b) by lia
  | H : context [Z.rem ?a ?b = 0] |- _ => rewrite (rem0 a b) in H by lia end.
Ltac addr_eq := match goal with
  | |- UCharArray.full ?a ?n ?l |-- UCharArray.full ?b ?n ?l =>
    replace b with a by (rewrite ?sizeof_uchar; lia); entailer!
  end.
Ltac splitfull := match goal with
  | |- ?L |-- ?R =>
    match R with
    | context [UCharArray.full ?p ?n (sublist 0 ?n ?l)] =>
      match L with
      | context [UCharArray.full ?q ?m l] => (try replace q with p by (rewrite ?sizeof_uchar; lia)); sep_apply (UCharArray.full_split_to_full p n m l); try entailer!; try addr_eq
      end
    end
  end.
Ltac gen64 := repeat (match goal with |- context [UInt64Array.full _ _ ?l] => assert_fails (is_var l); let v := fresh "gl" in generalize l; intro v end).
Ltac fu := match goal with |- UInt64Array.full ?p ?n ?l |-- UInt64Array.undef_full ?q ?m => replace q with p by (rewrite ?sizeof_uchar; lia); replace m with n by lia; apply UInt64Array.full_to_undef_full end.
Ltac vctail := try (simpl in *); try (rewrite ?sizeof_uchar in *); try apply Z.rem_1_r; r0; q2d; try (first [lia | (Z.div_mod_to_equations; lia)]).
From AvxP Require Import AvxRange.
From AvxP Require Import AvxLane.
From AvxP Require Import AvxMatch.
Ltac pel2 t := match t with ?a ** ?b => pel2 a; pel2 b
 | UInt64Array.full _ ?n _ => idtac "U64f" n
 | UInt64Array.undef_full _ ?n => idtac "U64u" n
 | UCharArray.full ?p ?n ?l => idtac "UCf" p n l
 | UCharArray.undef_full ?p ?n => idtac "UCu" p n
 | _ => idtac "?" t end.
Ltac dump := match goal with |- ?l |-- ?r => idtac "LHS"; pel2 l; idtac "RHS"; pel2 r | |- ?g => idtac "NONSPATIAL" g end.
Lemma uc_undef_split1 : forall p n, 1 <= n -> UCharArray.undef_full p n |-- p # UChar |->_ ** UCharArray.undef_full (p + 1 * sizeof ( UCHAR )) (n - 1).
Proof.
  intros p n Hn.
  sep_apply (UCharArray.undef_full_split_to_undef_full p 1 n).
  - sep_apply (UCharArray.undef_full_to_undef_seg p 1).
    pose proof (UCharArray.undef_seg_unfold p 0 1 ltac:(lia)) as [Hu _]. sep_apply Hu.
    pose proof (UCharArray.undef_seg_empty p 1) as [Hu2 _]. sep_apply Hu2.
    replace (p + 0 * sizeof (UCHAR)) with p by (rewrite sizeof_uchar; lia).
    replace (p + 1 * sizeof (UCHAR)) with (p + 1) by (rewrite sizeof_uchar; lia).
    rewrite ?sizeof_uchar, ?Z.mul_1_r. entailer!.
  - lia.
Qed.
Ltac gB1 := match goal with |- _ |-- ?p # UChar |->_ ** UCharArray.undef_full _ _ => sep_apply uc_undef_split1; [ entailer! | lia ] end.
Ltac M := apply split_pure_and_spatial_goals; [ (gen64; try (match goal with |- context [UndefStructPred__m256i _] => idtac | |- context [UndefStructPred__m128i _] => idtac end; try unfold UndefStructPred__m256i in *; try unfold UndefStructPred__m128i in *; csimpl); need_all; mm_loop) | pure_split ]; try pure_close; try (apply dump_spatial_left; solve [ vctail ]); try (apply dump_spatial_left; apply Z.land_nonneg; right; lia); try gB1.
Ltac T := gen64; entailer!; try (unfold UndefStructPred__m256i, UndefStructPred__m128i; csimpl; entailer!); try (apply dump_spatial_left); try fu; try splitfull; vctail.

Lemma sp_entail_wit_1 : xnn_x8_lut_ukernel__avx2_u128_entail_wit_1.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_entail_wit_1. left; intros; norm_k. apply split_pure_and_spatial_goals. 2: pure_split. all: (try inst_w). 1: (need_all; mm_loop). all: (try pure_close). all: (try (apply dump_spatial_left; solve [ vctail ])). all: (try find_len). all: (try land_close). all: (try (timeout 300 (solve [ tail_fin ]))). all: (try solve [ tail_close ]). all: (try solve [ cat_norm ]). all: (try solve [ chunks_eq2 ]). all: (try solve_chain). all: (try undef0). all: (try solve [ timeout 900 conv_eq ]). all: (try (apply dump_spatial_left; solve [ vctail ])).
Qed.

Lemma sp_entail_wit_14_1 : xnn_x8_lut_ukernel__avx2_u128_entail_wit_14_1.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_entail_wit_14_1. intros. apply split_pure_and_spatial_goals. 2: pure_split. all: (try inst_w). 1: (need_all; mm_loop). all: (try pure_close). all: (try (apply dump_spatial_left; solve [ vctail ])). all: (try find_len). all: (try land_close). all: (try (timeout 300 (solve [ tail_fin ]))). all: (try solve [ tail_close ]). all: (try solve [ cat_norm ]). all: (try solve [ chunks_eq2 ]). all: (try solve_chain). all: (try undef0). all: (try solve [ timeout 900 conv_eq ]). all: (try (apply dump_spatial_left; solve [ vctail ])).
Qed.

Lemma sp_partial_solve_wit_105 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_105.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_105;  intros; T.
Qed.

Lemma sp_partial_solve_wit_130 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_130.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_130;  intros; T.
Qed.

Lemma sp_partial_solve_wit_188 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_188.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_188;  intros; T.
Qed.

Lemma sp_partial_solve_wit_200 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_200.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_200;  intros; M.
Qed.

Lemma sp_partial_solve_wit_267 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_267.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_267;  intros; M.
Qed.

Lemma sp_partial_solve_wit_301 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_301.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_301;  intros; M.
Qed.

Lemma sp_partial_solve_wit_303 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_303.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_303;  intros; M.
Qed.

Lemma sp_partial_solve_wit_346 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_346.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_346;  intros; M.
Qed.

Lemma sp_partial_solve_wit_35 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_35.
Proof. intros _; unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_35_aux;  intros; T.
Qed.

Lemma sp_partial_solve_wit_362 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_362.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_362;  intros; M.
Qed.

Lemma sp_partial_solve_wit_401 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_401.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_401;  intros; M.
Qed.

Lemma sp_partial_solve_wit_45 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_45.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_45;  intros; T.
Qed.

Lemma sp_partial_solve_wit_469 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_469.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_469;  intros; M.
Qed.

Lemma sp_partial_solve_wit_495 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_495.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_495;  intros; M.
Qed.

Lemma sp_partial_solve_wit_501 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_501.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_501;  intros; T.
Qed.

Lemma sp_partial_solve_wit_574 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_574.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_574;  intros; T.
Qed.

Lemma sp_partial_solve_wit_601_pure : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_601_pure.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_601_pure;  intros; T.
Qed.

Lemma sp_partial_solve_wit_71 : xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_71.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_partial_solve_wit_71;  intros; M.
Qed.

Lemma sp_safety_wit_30 : xnn_x8_lut_ukernel__avx2_u128_safety_wit_30.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_safety_wit_30;  intros; T.
Qed.

Lemma sp_safety_wit_31 : xnn_x8_lut_ukernel__avx2_u128_safety_wit_31.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_safety_wit_31;  intros; T.
Qed.

Lemma sp_safety_wit_48 : xnn_x8_lut_ukernel__avx2_u128_safety_wit_48.
Proof. unfold xnn_x8_lut_ukernel__avx2_u128_safety_wit_48;  intros; T.
Qed.
