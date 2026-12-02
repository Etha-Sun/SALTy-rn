(* W09 _mm256_slli_epi32.  FINDING: the W09 contract has no range hypothesis on the count a1 (C `int`); the package function
   xl_slli uses Z.shiftl, a negative count is a right shift, while the hardware count is unsigned (>= 32 gives 0, as in the
   library).  So the package precondition does NOT imply the library precondition 0 <= imm < 256:
   xcx_W09_mm256_slli_epi32_neg is the counterexample (a1 = -1).  Equality holds on the library's precondition (the
   generated statement, need_lp.json) -- and also for every a1 >= 0. *)
Lemma xcx_W09_mm256_slli_epi32_neg :
  Zlength [2;0;0;0;0;0;0;0] = 8 /\ X86Lib.Xtac.lanes_ok [2;0;0;0;0;0;0;0] /\
  VektoAvx2.Lanes.xv_slli [2;0;0;0;0;0;0;0] (-1) <> X86Lib.X86Lib.x86_mm256_slli_epi32 [2;0;0;0;0;0;0;0] (-1).
Proof.
  split; [reflexivity|]. split.
  - unfold X86Lib.Xtac.lanes_ok. repeat constructor; lia.
  - vm_compute. intro H. discriminate H.
Qed.

Lemma xc_W09_mm256_slli_epi32 : forall (X : list Z) (a1 : Z), Zlength X = 8 -> X86Lib.Xtac.lanes_ok X -> 0 <= a1 < 256 -> VektoAvx2.Lanes.xv_slli X a1 = X86Lib.X86Lib.x86_mm256_slli_epi32 X a1.
Proof.
  intros; xdestr; cbv beta delta [VektoAvx2.Lanes.xv_slli VektoAvx2.Lanes.xl_slli VektoAvx2.Lanes.xu32_wrap VektoAvx2.Lanes.xu32_mod X86Lib.X86Lib.x86_mm256_slli_epi32 X86Lib.X86Base.lw1 X86Lib.X86Base.l_slli_epi32 X86Lib.X86Base.agen X86Lib.X86Base.M32]; xcomp.
  destruct (Z_lt_dec a1 32) as [Hl | Hl].
  - assert (E : a1 <? 32 = true) by (apply Z.ltb_lt; lia). rewrite E.
    repeat rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
  - assert (E : a1 <? 32 = false) by (apply Z.ltb_ge; lia). rewrite E. reflexivity.
Qed.
