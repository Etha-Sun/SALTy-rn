Lemma xc_W07_mm256_set1_ps : forall (a0 : fp32), X86Contracts.X86Lists.x86_set1_ps_list a0 = X86Lib.X86Lib.x86_mm256_set1_ps a0.
Proof.
  intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_set1_ps_list X86Contracts.X86Lists.xu X86Contracts.X86Lists.agen X86Contracts.X86Lanes.x86_set1_ps X86Contracts.X86Lanes.x86_lane_of_f PreluSpec.PreluCore.wrap32 X86Lib.X86Lib.x86_mm256_set1_ps X86Lib.X86Base.agen X86Lib.X86Base.bits32]; xcomp.
  pose proof (X86Lib.X86Base.bits32_range a0) as H.
  unfold X86Lib.X86Base.bits32, X86Lib.X86Base.M32 in H.
  assert (E : ((bits_of_fp32 a0 + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = bits_of_fp32 a0) by zlia.
  rewrite E. reflexivity.
Qed.
