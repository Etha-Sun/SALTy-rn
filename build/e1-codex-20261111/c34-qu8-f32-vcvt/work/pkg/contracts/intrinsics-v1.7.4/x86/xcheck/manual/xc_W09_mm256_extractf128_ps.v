Lemma xc_W09_mm256_extractf128_ps : forall (X : list Z) (a1 : Z), Zlength X = 8 -> X86Lib.Xtac.lanes_ok X -> 0 <= a1 -> a1 <= 1 -> VektoAvx2.Lanes.xv_extract128 a1 X = X86Lib.X86Lib.x86_mm256_extractf128_ps X a1.
Proof.
  intros; xdestr; cbv beta delta [VektoAvx2.Lanes.xv_extract128 VektoAvx2.Lanes.xv_idx4 VektoAvx2.Lanes.xl_sel128 X86Lib.X86Lib.x86_mm256_extractf128_ps X86Lib.X86Base.agen]; xcomp.
  assert (Hc : a1 = 0 \/ a1 = 1) by lia.
  destruct Hc as [Hc | Hc]; subst a1; reflexivity.
Qed.
