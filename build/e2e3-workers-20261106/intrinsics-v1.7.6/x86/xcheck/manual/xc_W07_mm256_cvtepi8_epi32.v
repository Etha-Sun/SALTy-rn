
Lemma xc_W07_mm256_cvtepi8_epi32 : forall (X0 : list Z), Zlength X0 = 4 -> X86Lib.Xtac.lanes_ok X0 -> X86Contracts.X86Lists.x86_cvtepi8_epi32_list X0 = X86Lib.X86Lib.x86_mm256_cvtepi8_epi32 X0.
Proof.
intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_cvtepi8_epi32_list X86Contracts.X86Lists.agen X86Contracts.X86Lanes.x86_cvtepi8_epi32 X86Contracts.X86Lists.xs X86Contracts.X86Lists.xu X86Contracts.X86Lanes.x86_byte PreluSpec.PreluCore.wrap32 X86Contracts.X86Lanes.wrap8 X86Lib.X86Lib.x86_mm256_cvtepi8_epi32 X86Lib.X86Base.agen X86Lib.X86Base.u32 X86Lib.X86Base.s8 X86Lib.X86Base.byte X86Lib.X86Base.M32].
apply map_ext_in; intros j Hj.
simpl in Hj.
repeat match goal with H : _ \/ _ |- _ => destruct H end.
all: first [ contradiction | (subst; repeat rewrite Z.shiftr_div_pow2 by zlia; xcomp; xnorm; zlia) ].
Qed.
