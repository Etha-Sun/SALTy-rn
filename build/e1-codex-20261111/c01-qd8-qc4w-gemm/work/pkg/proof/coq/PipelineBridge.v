From Coq Require Import ZArith Bool Lia.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib.
Require Import Observation FloatBridge FmaBridge FmaNanBridge FmaSwapBridge.
Require Import ClampExamples ClampBridge ObservationBridge IntegerBridge.
Module N := NeonLib.NeonLib.
Module R := VektoRvv.RvvModel.
Module RN := VektoRvv.RvvNan.
Local Open Scope Z_scope.
Definition neon_mul_choice (sw:bool) x y := if sw then N.nl_fmul y x else N.nl_fmul x y.
Definition neon_fma_choice (sw:bool) a x y := if sw then N.nl_fma a y x else N.nl_fma a x y.
Lemma neon_mul_range : forall x y,
 0<=x<4294967296 ->0<=y<4294967296 ->0<=N.nl_fmul x y<4294967296.
Proof.
 intros x y Hx Hy;unfold N.nl_fmul,N.nl_fbin.
 destruct (N.nl_procnan x y) as [r|] eqn:E.
 - exact (procnan_range x y r Hx Hy E).
 - destruct (N.isnan (N.bits32 (FloatLib.fp32_mul (N.of32 x) (N.of32 y))));
   [unfold N.DEFNAN;lia|apply N.bits32_range].
Qed.
Lemma neon_fma_range : forall a x y,
 0<=a<4294967296 ->0<=x<4294967296 ->0<=y<4294967296 ->0<=N.nl_fma a x y<4294967296.
Proof.
 intros a x y Ha Hx Hy;unfold N.nl_fma.
 repeat match goal with |-context[if ?c then _ else _]=>destruct c end;
 try assumption;try (apply quiet_range;assumption);try (unfold N.DEFNAN;lia);try lia.
 all: destruct (N.fin_me x) as [mx ex];destruct (N.fin_me y) as [my ey];destruct (N.fin_me a) as [ma ea];apply N.bits32_range.
Qed.
Lemma fma_after_related_mul : forall sw a x r y,
 0<=a<4294967296 ->0<=x<4294967296 ->0<=r<4294967296 ->0<=y<4294967296 ->
 RN.nan_eqv x r ->lane_related (neon_fma_choice sw a x y) (R.rv_ffma r y a).
Proof.
 intros sw a x r y Ha Hx Hr Hy [E|[Nx Nr]].
 - subst r;destruct sw;[apply neon_fma_swapped_rvv|apply neon_fma_rvv];assumption.
 - right;split.
   + unfold neon_fma_choice;destruct sw;apply neon_fma_nan;try lia;
     rewrite <-nan_tests_same in Nx by lia;tauto.
   + apply rvv_fma_nan;try lia;rewrite <-nan_tests_same in Nr by lia;tauto.
Qed.
Definition neon_pipeline ms fs acc inv scale bias lo hi :=
 neon_clamp (neon_fma_choice fs bias
   (neon_mul_choice ms (N.nl_scvtf (N.nl_shr_s32 acc 4)) inv) scale) lo hi.
Definition rvv_pipeline acc inv scale bias lo hi :=
 fixed_clamp (R.rv_ffma
   (R.rv_fmul (R.rv_fcvt_f_x (R.rv_sra32 acc 4)) inv) scale bias) lo hi.
Theorem floating_pipeline_bridge : forall ms fs acc inv scale bias lo hi,
 0<=acc<4294967296 ->0<=inv<4294967296 ->0<=scale<4294967296 ->
 0<=bias<4294967296 ->0<=lo<4294967296 ->0<=hi<4294967296 ->
 lane_related (neon_pipeline ms fs acc inv scale bias lo hi)
              (rvv_pipeline acc inv scale bias lo hi).
Proof.
 intros ms fs acc inv scale bias lo hi Ha Hi Hs Hb Hl Hh.
 unfold neon_pipeline,rvv_pipeline. rewrite both_integer_to_float by assumption.
 set (v:=R.rv_fcvt_f_x (R.rv_sra32 acc 4)).
 assert (Hv:0<=v<4294967296) by (unfold v,R.rv_fcvt_f_x;apply R.bits32_range).
 assert (Hm:0<=neon_mul_choice ms v inv<4294967296).
 { unfold neon_mul_choice;destruct ms;apply neon_mul_range;assumption. }
 assert (Hmr:0<=R.rv_fmul v inv<4294967296) by (unfold R.rv_fmul;apply R.bits32_range).
 assert (Em:RN.nan_eqv (neon_mul_choice ms v inv) (R.rv_fmul v inv)).
 { unfold neon_mul_choice;destruct ms;[apply neon_mul_swapped_rvv|apply neon_mul_rvv];assumption. }
 pose proof (fma_after_related_mul fs bias (neon_mul_choice ms v inv) (R.rv_fmul v inv) scale Hb Hm Hmr Hs Em) as Ef.
 assert (Hnf:0<=neon_fma_choice fs bias (neon_mul_choice ms v inv) scale<4294967296).
 { unfold neon_fma_choice;destruct fs;apply neon_fma_range;assumption. }
 assert (Hrf:0<=R.rv_ffma (R.rv_fmul v inv) scale bias<4294967296) by (unfold R.rv_ffma;apply R.bits32_range).
 eapply lane_related_transitive with (b:=neon_clamp (R.rv_ffma (R.rv_fmul v inv) scale bias) lo hi).
 - apply neon_clamp_range;assumption.
 - apply neon_clamp_range;assumption.
 - apply fixed_clamp_range;assumption.
 - apply neon_clamp_congruent;assumption.
 - apply clamp_repair_bridge;assumption.
Qed.
Print Assumptions floating_pipeline_bridge.
