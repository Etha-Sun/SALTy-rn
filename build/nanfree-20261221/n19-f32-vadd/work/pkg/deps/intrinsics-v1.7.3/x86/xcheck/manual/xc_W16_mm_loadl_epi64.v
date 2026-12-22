Lemma xc_W16_mm_loadl_epi64 : forall (b : Z) (n : Z) (i : Z) (T : list Z), Zlength T = n -> X86Lib.Xtac.bs_ok T -> 0 <= i -> i + 8 <= n -> VcvtLanes.AvxLanes.avx_loadl_epi64_list T i = X86Lib.X86Lib.x86_mm_loadl_epi64_b T i.
Proof.
  intros; xdestr; cbv beta delta [VcvtLanes.AvxLanes.avx_loadl_epi64_list VcvtLanes.AvxLanes.x_pack4 VcvtLanes.AvxLanes.x_byte X86Lib.X86Lib.x86_mm_loadl_epi64_b X86Lib.X86Base.agen X86Lib.X86Lib.x86_word_b X86Lib.X86Base.pk4]; xcomp.
  repeat rewrite Z.add_0_r. reflexivity.
Qed.
