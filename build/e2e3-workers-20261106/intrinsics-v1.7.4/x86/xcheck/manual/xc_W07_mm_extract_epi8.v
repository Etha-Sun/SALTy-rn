
Lemma xc_W07_mm_extract_epi8 : forall (V : list Z) (a1 : Z), Zlength V = 4 -> X86Lib.Xtac.lanes_ok V -> 0 <= a1 -> a1 < 16 -> X86Contracts.X86Lists.x86_extract_epi8_val V a1 = X86Lib.X86Lib.x86_mm_extract_epi8 V a1.
Proof.
intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_extract_epi8_val X86Contracts.X86Lanes.x86_extract_epi8 X86Contracts.X86Lists.xs X86Contracts.X86Lanes.x86_ubyte PreluSpec.PreluCore.wrap32 X86Lib.X86Lib.x86_mm_extract_epi8 X86Lib.X86Base.byte]; xcomp.
assert (a1 = 0 \/ a1 = 1 \/ a1 = 2 \/ a1 = 3 \/ a1 = 4 \/ a1 = 5 \/ a1 = 6 \/ a1 = 7 \/ a1 = 8 \/ a1 = 9 \/ a1 = 10 \/ a1 = 11 \/ a1 = 12 \/ a1 = 13 \/ a1 = 14 \/ a1 = 15) as HH by lia.
destruct HH as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]; subst a1; simpl; repeat rewrite Z.shiftr_div_pow2 by lia; xpow; zlia.
Qed.
