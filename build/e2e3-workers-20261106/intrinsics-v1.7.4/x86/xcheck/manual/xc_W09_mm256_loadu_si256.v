Lemma xc_W09_mm256_loadu_si256 : forall (b : Z) (i : Z) (n : Z) (T : list Z), Zlength T = n -> X86Lib.Xtac.i32_ok T -> 0 <= i -> i + 8 <= n -> VektoAvx2.Lanes.xv_load_i T i = X86Lib.X86Lib.x86_mm256_loadu_si256_i32 T i.
Proof.
  intros; xdestr; cbv beta delta [VektoAvx2.Lanes.xv_load_i VektoAvx2.Lanes.xl_int_lane VektoAvx2.Lanes.xv_idx8 VektoAvx2.Lanes.xu32_wrap VektoAvx2.Lanes.xu32_mod X86Lib.X86Lib.x86_mm256_loadu_si256_i32 X86Lib.X86Base.agen X86Lib.X86Base.u32 X86Lib.X86Base.M32]; xcomp.
  rewrite Z.add_0_r.
  rewrite (Z.add_comm 1 i), (Z.add_comm 2 i), (Z.add_comm 3 i), (Z.add_comm 4 i), (Z.add_comm 5 i), (Z.add_comm 6 i), (Z.add_comm 7 i).
  reflexivity.
Qed.
