(* Exact leaf reads used by the width FMA history. *)
From Coq Require Import ZArith List Bool Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
From C04Actual Require Import SnapshotFacts ArithmeticTactics WidthNumberFacts.
Local Open Scope Z_scope.
Lemma width_even : forall k, 0<=k -> Z.rem k 4=0 -> 2*(k/2)=k.
Proof.
 intros k Hk HM;rewrite Z.rem_mod_nonneg in HM by lia.
 pose proof (Z.div_mod k 4 ltac:(lia)) as HE;rewrite HM in HE; scalar_arithmetic.
Qed.
Lemma width_positive_block : forall k, 0<=k -> Z.rem k 4=0 -> k<>0 -> 4<=k.
Proof.
 intros k Hk HM Hnz;rewrite Z.rem_mod_nonneg in HM by lia.
 pose proof (Z.div_mod k 4 ltac:(lia)) as HE;rewrite HM in HE;lia.
Qed.
Lemma width_weight_read : forall F weights cn block off R j,
 0<=block -> 4*block<cn -> 0<=off<=108 -> 0<=j<4 ->
 n_vld1q_f32_mix_rel (Z.quot (weights+448*block-weights) 4+off)
 (some_all (snapshot F weights (112*Z.quot (cn+3) 4))) R ->
 lane j R=bits32 (get F (weights+4*(112*block+off+j))).
Proof.
 intros F weights cn block off R j Hb Hcn Ho Hj HR.
 repeat rewrite Z.quot_div_nonneg in * by lia.
 replace ((weights+448*block-weights)/4) with (112*block) in HR by scalar_arithmetic.
 apply (mix_snapshot_lane F weights (112*((cn+3)/4)) (112*block+off) R j);
 first [exact HR|lia|scalar_arithmetic].
Qed.
Lemma width_image_read : forall F base n k off R j,
 0<=k -> k+4<=n -> 0<=off<=8 -> 0<=j<4 ->
 n_vld1q_f32_mix_rel (Z.quot (base+12*k+4*off-base) 4)
 (some_all (snapshot F base (3*n+3))) R ->
 lane j R=bits32 (get F (base+4*(3*k+off+j))).
Proof.
 intros F base n k off R j Hk Hn Ho Hj HR.
 rewrite Z.quot_div_nonneg in HR by lia.
 replace ((base+12*k+4*off-base)/4) with (3*k+off) in HR by scalar_arithmetic.
 apply (mix_snapshot_lane F base (3*n+3) (3*k+off) R j);lia||assumption.
Qed.
Lemma width_carry_read : forall F base n k ci,
 0<=k -> k<=n -> Z.rem k 4=0 -> 0<=ci<3 ->
 lane (ci+1) (width_carry F base (3*n+3) k)=
 if k=?0 then 0 else bits32 (get F (base+4*(3*(k-1)+ci))).
Proof.
 intros F base n k ci Hk Hn HM Hi; unfold width_carry; destruct (Z.eqb_spec k 0) as [HE|HE].
 - unfold lane,n_vmovq_n_f32,rep;rewrite Znth_ngen by lia.
   change (bits32 (of32 0)=0);apply bits32_of32;unfold M32;lia.
 - assert (HK4:4<=k) by (apply width_positive_block;assumption).
   unfold lane,n_vld1q_f32;rewrite Znth_ngen by lia.
   unfold win_get;rewrite Znth_sublist by lia.
   change (bits32 (Znth (ci+1+(3*k-4)) (snapshot F base (3*n+3)) fp32_zero)=bits32 (get F (base+4*(3*(k-1)+ci)))).
   rewrite Znth_snapshot by lia;f_equal;f_equal;ring.
Qed.
Print Assumptions width_even.
Print Assumptions width_positive_block.
Print Assumptions width_weight_read.
Print Assumptions width_image_read.
Print Assumptions width_carry_read.
