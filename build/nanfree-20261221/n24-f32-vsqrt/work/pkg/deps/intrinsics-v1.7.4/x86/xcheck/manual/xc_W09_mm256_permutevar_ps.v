Lemma xcB_land3 : forall y, Z.land y 3 = y mod 4.
Proof. intros y. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma xcB_mod4 : forall y, y mod 4 = 0 \/ y mod 4 = 1 \/ y mod 4 = 2 \/ y mod 4 = 3.
Proof. intros y. zlia. Qed.
Ltac xperm_lane :=
  match goal with
  | |- context [Z.land ?y 3] =>
      rewrite (xcB_land3 y);
      destruct (xcB_mod4 y) as [Hc | [Hc | [Hc | Hc]]]; rewrite Hc; reflexivity
  end.
Lemma xc_W09_mm256_permutevar_ps : forall (X : list Z) (Y : list Z), Zlength X = 8 -> X86Lib.Xtac.lanes_ok X -> Zlength Y = 8 -> X86Lib.Xtac.lanes_ok Y -> VektoAvx2.Lanes.xv_permutevar X Y = X86Lib.X86Lib.x86_mm256_permutevar_ps X Y.
Proof.
  intros; xdestr; cbv beta delta [VektoAvx2.Lanes.xv_permutevar VektoAvx2.Lanes.xl_sel4 VektoAvx2.Lanes.xv_idx8 X86Lib.X86Lib.x86_mm256_permutevar_ps X86Lib.X86Base.agen]; xcomp.
  repeat (apply cons_eq_intro; [ xperm_lane | ]); reflexivity.
Qed.
