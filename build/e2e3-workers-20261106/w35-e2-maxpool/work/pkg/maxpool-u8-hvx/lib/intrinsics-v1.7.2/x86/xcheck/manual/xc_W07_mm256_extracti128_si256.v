Lemma xc_W07_mm256_extracti128_si256 : forall (X0 : list Z) (a1 : Z), Zlength X0 = 8 -> X86Lib.Xtac.lanes_ok X0 -> 0 <= a1 -> a1 <= 1 -> X86Contracts.X86Lists.x86_extracti128_list X0 a1 = X86Lib.X86Lib.x86_mm256_extracti128_si256 X0 a1.
Proof.
  intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_extracti128_list X86Contracts.X86Lists.agen X86Lib.X86Lib.x86_mm256_extracti128_si256 X86Lib.X86Base.agen]; xcomp.
  assert (Hc : a1 = 0 \/ a1 = 1) by lia.
  destruct Hc as [Hc | Hc]; subst a1; reflexivity.
Qed.
