
Lemma xc_W07_mm_storeu_si32 : forall (W : list Z) (V : list Z), Zlength W = 4 -> X86Lib.Xtac.bs_ok W -> Zlength V = 4 -> X86Lib.Xtac.lanes_ok V -> X86Contracts.X86Lists.x86_storeu_si32_list V = X86Lib.X86Lib.x86_store_bytes_s V 4.
Proof.
intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_storeu_si32_list X86Contracts.X86Lists.xs X86Contracts.X86Lanes.x86_st32 PreluSpec.PreluCore.wrap32 X86Contracts.X86Lanes.x86_byte X86Contracts.X86Lanes.wrap8 X86Lib.X86Lib.x86_store_bytes_s X86Lib.X86Base.agen X86Lib.X86Base.s8 X86Lib.X86Base.byte].
repeat rewrite Z.shiftr_div_pow2 by lia.
xcomp.
repeat (apply cons_eq_intro; [ xnorm; zlia | ]).
reflexivity.
Qed.
