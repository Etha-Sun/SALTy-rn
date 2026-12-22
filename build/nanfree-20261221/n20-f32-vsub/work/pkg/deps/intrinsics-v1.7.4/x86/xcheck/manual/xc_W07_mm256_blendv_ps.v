Lemma xcB_bit31 : forall m, 0 <= m < 4294967296 -> Z.testbit m 31 = (2147483648 <=? m).
Proof.
  intros m Hm. pose proof (Z.testbit_spec' m 31 ltac:(lia)) as H.
  change (2 ^ 31) with 2147483648 in H.
  destruct (Z.testbit m 31) eqn:E; destruct (2147483648 <=? m) eqn:F; simpl in H;
    try reflexivity; [apply Z.leb_gt in F | apply Z.leb_le in F]; exfalso; zlia.
Qed.
Lemma xcB_blendv_lane : forall m b c, 0 <= m < 4294967296 -> 0 <= b < 4294967296 -> 0 <= c < 4294967296 ->
  (if (m + 2147483648) mod 4294967296 - 2147483648 <? 0 then (b + 2147483648) mod 4294967296 - 2147483648
   else (c + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = if Z.testbit m 31 then b else c.
Proof.
  intros m b c Hm Hb Hc. rewrite xcB_bit31 by assumption.
  destruct (2147483648 <=? m) eqn:F; [apply Z.leb_le in F | apply Z.leb_gt in F].
  - rewrite (proj2 (Z.ltb_lt _ _)) by zlia. zlia.
  - rewrite (proj2 (Z.ltb_ge _ _)) by zlia. zlia.
Qed.
Lemma xc_W07_mm256_blendv_ps : forall (X0 : list Z) (X1 : list Z) (X2 : list Z), Zlength X0 = 8 -> X86Lib.Xtac.lanes_ok X0 -> Zlength X1 = 8 -> X86Lib.Xtac.lanes_ok X1 -> Zlength X2 = 8 -> X86Lib.Xtac.lanes_ok X2 -> X86Contracts.X86Lists.x86_blendv_ps_list X0 X1 X2 = X86Lib.X86Lib.x86_mm256_blendv_ps X0 X1 X2.
Proof.
  intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_blendv_ps_list X86Contracts.X86Lanes.x86_blendv_ps X86Contracts.X86Lists.amap3 X86Contracts.X86Lists.xu X86Contracts.X86Lists.xs X86Contracts.X86Lists.agen PreluSpec.PreluCore.wrap32 X86Lib.X86Lib.x86_mm256_blendv_ps X86Lib.X86Base.l_blendv_ps X86Lib.X86Base.lw3 X86Lib.X86Base.agen]; xcomp.
  repeat (apply cons_eq_intro; [ apply xcB_blendv_lane; assumption | ]); reflexivity.
Qed.
