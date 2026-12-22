Lemma xcB_cmp_lane : forall x y,
  bits_of_fp32 (match Binary.Bcompare 24 128 x y with Some Datatypes.Lt => fp32_of_bits 4294967295 | _ => fp32_of_bits 0 end)
  = (if match Binary.Bcompare 24 128 x y with Some Datatypes.Lt => true | _ => false end then 4294967295 else 0).
Proof.
  intros x y. destruct (Binary.Bcompare 24 128 x y) as [[| |]|]; cbv iota; apply X86Lib.Xtac.bof; lia.
Qed.
Lemma xc_W10_mm256_cmp_ps : forall (X : list Z) (Y : list Z), Zlength X = 8 -> X86Lib.Xtac.lanes_ok X -> Zlength Y = 8 -> X86Lib.Xtac.lanes_ok Y -> SigLanes.AvxLists.avx_cmp_lt_os_list X Y = X86Lib.X86Lib.x86_mm256_cmp_ps X Y 1.
Proof.
  intros; xdestr; cbv beta delta [SigLanes.AvxLists.avx_cmp_lt_os_list SigLanes.LaneBase.of32 SigLanes.AvxLanes.avx_cmp_lt_os SigLanes.AvxLists.amap2 SigLanes.LaneBase.bits32 SigLanes.AvxLists.agen X86Lib.X86Lib.x86_mm256_cmp_ps X86Lib.X86Base.lw2 X86Lib.X86Base.l_cmp_ps X86Lib.X86Base.agen X86Lib.X86Base.of32]; xcomp.
  repeat (apply cons_eq_intro; [ apply xcB_cmp_lane | ]); reflexivity.
Qed.
