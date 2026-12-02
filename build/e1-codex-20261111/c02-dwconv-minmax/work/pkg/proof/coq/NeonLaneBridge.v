From Coq Require Import ZArith Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From Dwconv Require Import Schedules.
From Dwconv Require Export ArithmeticBridge SourceFacts.
Local Open Scope Z_scope.
Ltac nb_range_auto := first[assumption|apply bits32_range
 |apply nb_fma_range;nb_range_auto|apply nb_fbin_range;nb_range_auto
 |apply nb_max_range;nb_range_auto|apply nb_min_range;nb_range_auto].
Lemma neon_lane_choices : forall b i0 k0 i1 k1 i2 k2 lo hi r0 r1 r2 r3,
 nb_range b ->nb_range i0 ->nb_range k0 ->nb_range i1 ->nb_range k1 ->
 nb_range i2 ->nb_range k2 ->nb_range lo ->nb_range hi ->
 (r0=nl_fma b i0 k0 \/r0=nl_fma b k0 i0)->
 (r1=nl_fmul i1 k1 \/r1=nl_fmul k1 i1)->
 (r2=nl_fma r0 i2 k2 \/r2=nl_fma r0 k2 i2)->
 (r3=nl_fadd r2 r1 \/r3=nl_fadd r1 r2)->
 nb_class(nl_fmin(nl_fmax r3 lo)hi)(neon_lane b i0 k0 i1 k1 i2 k2 lo hi).
Proof.
 intros b i0 k0 i1 k1 i2 k2 lo hi r0 r1 r2 r3 Hb Hi0 Hk0 Hi1 Hk1 Hi2 Hk2 Hlo Hhi H0 H1 H2 H3.
 destruct(nb_selected_fma b i0 k0 r0 Hb Hi0 Hk0 H0)as[Hr0 HC0].
 destruct(nb_selected_mul i1 k1 r1 Hi1 Hk1 H1)as[Hr1 HC1].
 destruct(nb_selected_fma r0 i2 k2 r2 Hr0 Hi2 Hk2 H2)as[Hr2 HC2].
 destruct(nb_selected_add r2 r1 r3 Hr2 Hr1 H3)as[Hr3 HC3].
 assert(HC2':nb_class r2(nl_fma(nl_fma b i0 k0)i2 k2)).
 { eapply nb_class_trans;[exact HC2|]. apply nb_fma_congr;
   try nb_range_auto;try apply nb_class_refl;exact HC0. }
 assert(HC3':nb_class r3(nl_fadd(nl_fma(nl_fma b i0 k0)i2 k2)(nl_fmul i1 k1))).
 { eapply nb_class_trans;[exact HC3|]. apply nb_fbin_congr;
   nb_range_auto. }
 unfold neon_lane. apply nb_min_congr_left;try nb_range_auto.
 apply nb_max_congr_left;nb_range_auto.
Qed.
Lemma nb_class_observed : forall x y,nb_range x ->nb_range y ->nb_class x y ->
 dw_observe(fp32_of_bits x)(fp32_of_bits y).
Proof.
 intros x y Hx Hy[Heq|[Hnx Hny]].
 - subst y. apply dw_observe_refl.
 - right;split;unfold fp32_isNaN.
   + exact(nan_of32 x (proj1 Hx) Hnx).
   + exact(nan_of32 y (proj1 Hy) Hny).
Qed.
Print Assumptions neon_lane_choices.
Print Assumptions nb_class_observed.
