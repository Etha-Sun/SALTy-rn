Lemma xc_W10_mm_slli_epi32 : forall (X : list Z) (imm : Z), Zlength X = 4 -> X86Lib.Xtac.lanes_ok X -> 0 <= imm -> imm <= 31 -> SigLanes.AvxLists.avx_slli128_list X imm = X86Lib.X86Lib.x86_mm_slli_epi32 X imm.
Proof.
  intros; xdestr; cbv beta delta [SigLanes.AvxLists.avx_slli128_list SigLanes.AvxLists.amap1 SigLanes.AvxLanes.avx_slli_epi32 SigLanes.AvxLists.agen SigLanes.LaneBase.M32 X86Lib.X86Lib.x86_mm_slli_epi32 X86Lib.X86Base.lw1 X86Lib.X86Base.l_slli_epi32 X86Lib.X86Base.agen X86Lib.X86Base.M32]; xcomp.
  assert (E1 : (0 <=? imm) && (imm <=? 31) = true) by (apply andb_true_iff; split; apply Z.leb_le; lia).
  assert (E2 : imm <? 32 = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2. repeat rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.
