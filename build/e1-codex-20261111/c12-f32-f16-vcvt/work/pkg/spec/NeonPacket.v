(* Representation and pointwise facts for the actual NEON store payload. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C12 Require Import Numeric BlockModels Literals.
Import ListNotations.
Local Open Scope Z_scope.
Definition c12_vec32 (X:list Z) := forall j,0<=j<4 -> 0<=lane j X<4294967296.
Lemma c12_vec32_Forall : forall X,Zlength X=4 -> c12_vec32 X ->
 Forall (fun x => 0<=x<4294967296) X.
Proof.
 intros X HL H. apply Forall_forall;intros x Hx. apply In_nth with (d:=0) in Hx.
 destruct Hx as [i [Hi E]]. subst x.
 specialize (H (Z.of_nat i) ltac:(rewrite Zlength_correct in HL;lia)).
 unfold lane,Znth in H;rewrite Nat2Z.id in H;exact H.
Qed.
Lemma c12_reinterpret32 : forall X,Zlength X=4 -> c12_vec32 X ->
 regcast 32 32 4 X=X.
Proof.
 intros X HL H. apply regcast_same;[lia|exact HL|].
 change (Forall (fun x=>0<=x<4294967296) X). apply c12_vec32_Forall;assumption.
Qed.
Lemma c12_fabs_range : forall z,0<=nl_fabs z<4294967296.
Proof.
 intro z. unfold nl_fabs. change 2147483647 with (Z.ones 31).
 rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound z (2^31) ltac:(lia));change (2^31) with 2147483648 in *;lia.
Qed.
Lemma c12_vabs_vec32 : forall X,c12_vec32 (n_vabsq_f32 X).
Proof.
 intros X j Hj. unfold n_vabsq_f32,map1,lane. rewrite Znth_ngen by lia. apply c12_fabs_range.
Qed.
Lemma c12_vabs_length : forall X,Zlength (n_vabsq_f32 X)=4.
Proof. intros;unfold n_vabsq_f32,map1;apply Zlength_ngen;lia. Qed.
Lemma c12_nl_fbin_range : forall f x y,
 0<=x<4294967296 -> 0<=y<4294967296 -> 0<=nl_fbin f x y<4294967296.
Proof.
 intros f x y Hx Hy. unfold nl_fbin,nl_procnan.
 destruct (issnan x);[apply quiet_range;exact Hx|].
 destruct (issnan y);[apply quiet_range;exact Hy|].
 destruct (isnan x);[exact Hx|]. destruct (isnan y);[exact Hy|].
 destruct (isnan (bits32 (f (of32 x) (of32 y))));[unfold DEFNAN;lia|].
 pose proof (bits32_range (f (of32 x) (of32 y))) as H;unfold M32 in H;exact H.
Qed.
Lemma c12_vmul_vec32 : forall X Y,c12_vec32 X -> c12_vec32 Y ->c12_vec32 (n_vmulq_f32 X Y).
Proof.
 intros X Y HX HY j Hj. unfold n_vmulq_f32,map2,lane. rewrite Znth_ngen by lia.
 apply c12_nl_fbin_range;[apply HX|apply HY];exact Hj.
Qed.
Lemma c12_vadd_vec32 : forall X Y,c12_vec32 X -> c12_vec32 Y ->c12_vec32 (n_vaddq_f32 X Y).
Proof.
 intros X Y HX HY j Hj. unfold n_vaddq_f32,map2,lane. rewrite Znth_ngen by lia.
 apply c12_nl_fbin_range;[apply HX|apply HY];exact Hj.
Qed.
Lemma c12_vdup_f32_vec32 : forall c,c12_vec32 (n_vdupq_n_f32 c).
Proof.
 intros c j Hj. unfold n_vdupq_n_f32,rep,lane. rewrite Znth_ngen by lia.
 pose proof (bits32_range c) as H;unfold M32 in H;exact H.
Qed.
Print Assumptions c12_reinterpret32.
Print Assumptions c12_vabs_vec32.
Print Assumptions c12_vmul_vec32.
Print Assumptions c12_vadd_vec32.
Definition c12_neon_bias (X:list Z) := n_vmaxq_u32
 (n_vandq_u32 (n_vaddq_u32 X (n_vdupq_n_u32 125829120)) (n_vdupq_n_u32 2139095040))
 (n_vdupq_n_u32 1073741824).
Lemma c12_vbias_vec32 : forall X,c12_vec32 (c12_neon_bias X).
Proof.
 intros X j Hj. unfold c12_neon_bias,n_vmaxq_u32,n_vandq_u32,n_vaddq_u32,n_vdupq_n_u32,map2,rep.
 repeat progress (unfold lane;repeat rewrite Znth_ngen by lia).
 change (w32 125829120) with 125829120. change (w32 2139095040) with 2139095040.
 change (w32 1073741824) with 1073741824.
 match goal with |- 0<=Z.max (Z.land ?a ?m) ?c<4294967296 =>
   assert (Ha:0<=a<4294967296) by apply w32_range;
   assert (Hb:0<=Z.land a m<4294967296) by (apply land_range32;[exact Ha|lia]);
   destruct (Z.max_spec (Z.land a m) c) as [[H E]|[H E]];rewrite E;lia end.
Qed.
Lemma c12_vbias_length : forall X,Zlength (c12_neon_bias X)=4.
Proof. intros;unfold c12_neon_bias,n_vmaxq_u32,map2;apply Zlength_ngen;lia. Qed.
Lemma c12_vmul_length : forall X Y,Zlength (n_vmulq_f32 X Y)=4.
Proof. intros;unfold n_vmulq_f32,map2;apply Zlength_ngen;lia. Qed.
Lemma c12_vadd_length : forall X Y,Zlength (n_vaddq_f32 X Y)=4.
Proof. intros;unfold n_vaddq_f32,map2;apply Zlength_ngen;lia. Qed.
Print Assumptions c12_vbias_vec32.

Lemma c12_w16_ones : forall x,w16 x=Z.land x (Z.ones 16).
Proof. intros;unfold w16;rewrite Z.land_ones by lia;reflexivity. Qed.
Lemma c12_w16_land : forall a b,w16 (Z.land a b)=Z.land (w16 a) (w16 b).
Proof.
 intros a b;rewrite !c12_w16_ones;apply Z.bits_inj';intros i Hi.
 rewrite !Z.land_spec;destruct (Z.testbit a i),(Z.testbit b i),(Z.testbit (Z.ones 16) i);reflexivity.
Qed.
Lemma c12_w16_lor : forall a b,w16 (Z.lor a b)=Z.lor (w16 a) (w16 b).
Proof.
 intros a b;rewrite !c12_w16_ones;apply Z.bits_inj';intros i Hi.
 rewrite !Z.land_spec,!Z.lor_spec,!Z.land_spec;destruct (Z.testbit a i),(Z.testbit b i),(Z.testbit (Z.ones 16) i);reflexivity.
Qed.
Lemma c12_w16_lxor : forall a b,w16 (Z.lxor a b)=Z.lxor (w16 a) (w16 b).
Proof.
 intros a b;rewrite !c12_w16_ones;apply Z.bits_inj';intros i Hi.
 rewrite !Z.land_spec,!Z.lxor_spec,!Z.land_spec;destruct (Z.testbit a i),(Z.testbit b i),(Z.testbit (Z.ones 16) i);reflexivity.
Qed.
Lemma c12_word16_binary_range : forall f,
 (forall a b,w16 (f a b)=f (w16 a) (w16 b)) ->forall a b,
 0<=a<65536 ->0<=b<65536 ->0<=f a b<65536.
Proof.
 intros f Hf a b Ha Hb.
 assert (Ea:w16 a=a) by (unfold w16;apply Z.mod_small;exact Ha).
 assert (Eb:w16 b=b) by (unfold w16;apply Z.mod_small;exact Hb).
 specialize (Hf a b);rewrite Ea,Eb in Hf;rewrite <- Hf;apply w16_range.
Qed.
Lemma c12_land16_range : forall a b,0<=a<65536 ->0<=b<65536 ->0<=Z.land a b<65536.
Proof. exact (c12_word16_binary_range Z.land c12_w16_land). Qed.
Lemma c12_lor16_range : forall a b,0<=a<65536 ->0<=b<65536 ->0<=Z.lor a b<65536.
Proof. exact (c12_word16_binary_range Z.lor c12_w16_lor). Qed.
Lemma c12_lxor16_range : forall a b,0<=a<65536 ->0<=b<65536 ->0<=Z.lxor a b<65536.
Proof. exact (c12_word16_binary_range Z.lxor c12_w16_lxor). Qed.
Definition c12_vec16 (X:list Z) :=forall j,0<=j<4 ->0<=lane j X<65536.
Lemma c12_vmovn_vec16 : forall X,c12_vec16 (n_vmovn_u32 X).
Proof. intros X j Hj;unfold n_vmovn_u32,map1,lane;rewrite Znth_ngen by lia;apply w16_range. Qed.
Lemma c12_vshrn_vec16 : forall X k,c12_vec16 (n_vshrn_n_u32 X k).
Proof. intros X k j Hj;unfold n_vshrn_n_u32,map1,lane;rewrite Znth_ngen by lia;apply w16_range. Qed.
Lemma c12_vadd_vec16 : forall X Y,c12_vec16 (n_vadd_u16 X Y).
Proof. intros X Y j Hj;unfold n_vadd_u16,map2,lane;rewrite Znth_ngen by lia;apply w16_range. Qed.
Lemma c12_vand_vec16 : forall X Y,c12_vec16 X ->c12_vec16 Y ->c12_vec16 (n_vand_u16 X Y).
Proof. intros X Y HX HY j Hj;unfold n_vand_u16,map2,lane;rewrite Znth_ngen by lia;apply c12_land16_range;[apply HX|apply HY];exact Hj. Qed.
Lemma c12_vorr_vec16 : forall X Y,c12_vec16 X ->c12_vec16 Y ->c12_vec16 (n_vorr_u16 X Y).
Proof. intros X Y HX HY j Hj;unfold n_vorr_u16,map2,lane;rewrite Znth_ngen by lia;apply c12_lor16_range;[apply HX|apply HY];exact Hj. Qed.
Lemma c12_vbsl_vec16 : forall M X Y,c12_vec16 M ->c12_vec16 X ->c12_vec16 Y ->c12_vec16 (n_vbsl_u16 M X Y).
Proof.
 intros M X Y HM HX HY j Hj;unfold n_vbsl_u16,map3,lane;rewrite Znth_ngen by lia.
 apply c12_lor16_range;apply c12_land16_range;try apply HM;try apply HX;try apply HY;try exact Hj.
 apply c12_lxor16_range;[apply HM;exact Hj|lia].
Qed.
Lemma c12_repeat_vec16 : forall c,0<=c<65536 ->c12_vec16 (repeat c 4).
Proof.
 intros c H. change (repeat c 4) with (rep 4 c).
 intros j Hj;unfold rep,lane;rewrite Znth_ngen by lia;exact H.
Qed.
Lemma c12_vst1_u16_id : forall X,Zlength X=4 ->c12_vec16 X ->n_vst1_u16 X=X.
Proof.
 intros X HL H. rewrite <- (ngen_Znth_id X 4 HL) at 2.
 unfold n_vst1_u16,lane;apply ngen_ext;intros j Hj.
 unfold w16;apply Z.mod_small;apply H;exact Hj.
Qed.
Print Assumptions c12_vst1_u16_id.
