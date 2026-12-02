From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From Qs8Model Require Import FloatComm NeonNumbers NeonConstants RvvFacts.
Local Open Scope Z_scope.
Lemma qs8_ngen_lane : forall n f j,0<=j<n -> NeonLib.lane j(ngen n f)=f j.
Proof. intros. change (Znth j (vgen n f) 0=f j). apply Znth_vgen;assumption. Qed.
Lemma qs8_fbin_comm_l : forall (f:fp32->fp32->fp32),
 (forall x y,f x y=f y x) -> forall x y,NeonLib.isnan x=false -> nl_fbin f x y=nl_fbin f y x.
Proof.
 intros f Hc x y Hx. unfold nl_fbin,nl_procnan.
 rewrite (issnan_nonnan x Hx),Hx.
 destruct(issnan y);[reflexivity|]. destruct(NeonLib.isnan y);[reflexivity|].
 now rewrite Hc.
Qed.
Lemma qs8_mul_comm : forall X Y,
 (forall j,0<=j<4 -> NeonLib.isnan(NeonLib.lane j X)=false) ->
 n_vmulq_f32 X Y=n_vmulq_f32 Y X.
Proof.
 intros X Y HX. unfold n_vmulq_f32,NeonLib.map2.
 change(vgen 4(fun j=>nl_fmul(NeonLib.lane j X)(NeonLib.lane j Y))=
 vgen 4(fun j=>nl_fmul(NeonLib.lane j Y)(NeonLib.lane j X))).
 apply qs8_vgen_ext. intros j Hj. apply qs8_fbin_comm_l;[apply qs8_fp32_mul_comm|auto].
Qed.
Lemma qs8_add_magic_comm : forall X,
 n_vaddq_f32 X (n_vdupq_n_f32 qm_magic)=n_vaddq_f32 (n_vdupq_n_f32 qm_magic) X.
Proof.
 intro X. unfold n_vaddq_f32,NeonLib.map2.
 change(vgen 4(fun j=>nl_fadd(NeonLib.lane j X)(NeonLib.lane j(n_vdupq_n_f32 qm_magic)))=
 vgen 4(fun j=>nl_fadd(NeonLib.lane j(n_vdupq_n_f32 qm_magic))(NeonLib.lane j X))).
 apply qs8_vgen_ext. intros j Hj. symmetry. apply qs8_fbin_comm_l;[apply qs8_fp32_add_comm|].
 unfold n_vdupq_n_f32,NeonLib.rep. rewrite qs8_ngen_lane by assumption. vm_compute. reflexivity.
Qed.
Lemma qs8_converted_product_nonnan : forall X Y j,0<=j<4 ->
 NeonLib.isnan(NeonLib.lane j(n_vcvtq_f32_s32(n_vmull_s16 X Y)))=false.
Proof.
 intros X Y j Hj. unfold n_vcvtq_f32_s32,n_vmull_s16,NeonLib.map1,NeonLib.map2.
 rewrite !qs8_ngen_lane by assumption. apply qs8_scvtf_nonnan.
Qed.
Lemma qs8_resolve_mul : forall X Y sc V,
 n_vmulq_f32_rel (n_vcvtq_f32_s32(n_vmull_s16 X Y)) (n_vdupq_n_f32 sc) V ->
 V=n_vmulq_f32 (n_vcvtq_f32_s32(n_vmull_s16 X Y)) (n_vdupq_n_f32 sc).
Proof.
 intros X Y sc V H. apply n_vmulq_f32_rel_iff in H. destruct H as [HL|HR];[exact HL|subst V].
 symmetry. apply qs8_mul_comm. intros;apply qs8_converted_product_nonnan;assumption.
Qed.
Lemma qs8_resolve_add : forall X V,
 n_vaddq_f32_rel X (n_vdupq_n_f32 qm_magic) V -> V=n_vaddq_f32 X(n_vdupq_n_f32 qm_magic).
Proof.
 intros X V H. apply n_vaddq_f32_rel_iff in H. destruct H as [HL|HR];[exact HL|subst V].
 symmetry. apply qs8_add_magic_comm.
Qed.
Print Assumptions qs8_resolve_mul.
Print Assumptions qs8_resolve_add.
Lemma qs8_fbin_range : forall f x y,
 0<=x<4294967296 ->0<=y<4294967296 -> 0<=nl_fbin f x y<4294967296.
Proof.
 intros f x y Hx Hy. unfold nl_fbin,nl_procnan.
 destruct(issnan x);[apply quiet_range;assumption|].
 destruct(issnan y);[apply quiet_range;assumption|].
 destruct(NeonLib.isnan x);[assumption|]. destruct(NeonLib.isnan y);[assumption|].
 destruct(NeonLib.isnan(NeonLib.bits32(f(NeonLib.of32 x)(NeonLib.of32 y)))) eqn:E;
 [unfold DEFNAN;lia|apply NeonLib.bits32_range].
Qed.
Lemma qs8_ngen_length : forall n (f:Z->Z),0<=n ->Zlength(ngen n f)=n.
Proof. intros. change(Zlength(vgen n f)=n). apply Zlength_vgen;assumption. Qed.
Lemma qs8_ngen_forall : forall n f (P:Z->Prop),
 (forall j,0<=j<n ->P(f j)) ->Forall P(ngen n f).
Proof.
 intros n f P H. unfold ngen. apply Forall_forall. intros v Hv.
 apply in_map_iff in Hv. destruct Hv as [j [<- Hj]].
 apply In_nth with(d:=0) in Hj. destruct Hj as [k [Hk E]].
 rewrite Zseq_length in Hk. rewrite Zseq_nth in E by lia. subst j. apply H;lia.
Qed.
Lemma qs8_product_range : forall A B,
 Forall(fun v=>0<=v<4294967296)(n_vcvtq_f32_s32(n_vmull_s16 A B)).
Proof.
 intros. unfold n_vcvtq_f32_s32,NeonLib.map1. apply qs8_ngen_forall.
 intros. unfold nl_scvtf. apply NeonLib.bits32_range.
Qed.
Lemma qs8_dup_range : forall sc,Forall(fun v=>0<=v<4294967296)(n_vdupq_n_f32 sc).
Proof. intro. unfold n_vdupq_n_f32,NeonLib.rep. apply qs8_ngen_forall. intros;apply NeonLib.bits32_range. Qed.
Lemma qs8_binvec_range : forall f A B,
 Forall(fun v=>0<=v<4294967296)A ->Forall(fun v=>0<=v<4294967296)B ->
 Zlength A=4 ->Zlength B=4 ->
 Forall(fun v=>0<=v<4294967296)(NeonLib.map2 4(nl_fbin f) A B).
Proof.
 intros f A B HA HB HAl HBl. unfold NeonLib.map2. apply qs8_ngen_forall. intros j Hj.
 apply qs8_fbin_range;apply Znth_range;auto;lia.
Qed.
Lemma qs8_mul_length : forall A B,Zlength(n_vmulq_f32 A B)=4.
Proof. intros. apply qs8_ngen_length;lia. Qed.
Lemma qs8_add_length : forall A B,Zlength(n_vaddq_f32 A B)=4.
Proof. intros. apply qs8_ngen_length;lia. Qed.
Lemma qs8_product_length : forall A B,Zlength(n_vcvtq_f32_s32(n_vmull_s16 A B))=4.
Proof. intros. apply qs8_ngen_length;lia. Qed.
Lemma qs8_dup_length : forall sc,Zlength(n_vdupq_n_f32 sc)=4.
Proof. intro. apply qs8_ngen_length;lia. Qed.
Lemma qs8_reinterpret_computed : forall A B sc,
 n_vreinterpretq_s32_f32
 (n_vaddq_f32(n_vmulq_f32(n_vcvtq_f32_s32(n_vmull_s16 A B))(n_vdupq_n_f32 sc))(n_vdupq_n_f32 qm_magic))=
 n_vaddq_f32(n_vmulq_f32(n_vcvtq_f32_s32(n_vmull_s16 A B))(n_vdupq_n_f32 sc))(n_vdupq_n_f32 qm_magic).
Proof.
 intros. apply regcast_same;[lia|apply qs8_add_length|].
 apply qs8_binvec_range;try apply qs8_dup_range;try apply qs8_dup_length;try apply qs8_mul_length.
 apply qs8_binvec_range;[apply qs8_product_range|apply qs8_dup_range|apply qs8_product_length|apply qs8_dup_length].
Qed.
Lemma qs8_smax : forall a b,NeonLib.s8(nl_smax8 a b)=Z.max(NeonLib.s8 a)(NeonLib.s8 b).
Proof.
 intros. unfold nl_smax8. destruct(NeonLib.s8 a <? NeonLib.s8 b) eqn:E.
 - apply Z.ltb_lt in E. rewrite Z.max_r by lia. reflexivity.
 - apply Z.ltb_ge in E. rewrite Z.max_l by lia. reflexivity.
Qed.
Lemma qs8_smin : forall a b,NeonLib.s8(nl_smin8 a b)=Z.min(NeonLib.s8 a)(NeonLib.s8 b).
Proof.
 intros. unfold nl_smin8. destruct(NeonLib.s8 b <? NeonLib.s8 a) eqn:E.
 - apply Z.ltb_lt in E. rewrite Z.min_r by lia. reflexivity.
 - apply Z.ltb_ge in E. rewrite Z.min_l by lia. reflexivity.
Qed.
Print Assumptions qs8_reinterpret_computed.
