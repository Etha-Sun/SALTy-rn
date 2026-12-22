
Lemma xc_W12_mm_cvtsi128_si32_avx_u8_h : forall (V : list Z), Zlength V = 4 -> X86Lib.Xtac.lanes_ok V -> AvxM.AvxModel.avx_cvtsi128_si32 V = X86Lib.X86Lib.x86_mm_cvtsi128_si32 V.
Proof.
intros; xdestr; cbv beta delta [AvxM.AvxModel.avx_cvtsi128_si32 AvxM.AvxModel.s32of X86Lib.X86Lib.x86_mm_cvtsi128_si32 X86Lib.X86Base.s32 X86Lib.X86Base.M32]; xcomp.
xnorm. reflexivity.
Qed.
