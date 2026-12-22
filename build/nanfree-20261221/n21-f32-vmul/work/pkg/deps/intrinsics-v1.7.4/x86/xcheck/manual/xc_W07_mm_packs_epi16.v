
Lemma wrap_sum : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  ((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.
Proof. intros. zlia. Qed.
Lemma half_lo : forall a, ((a + 2147483648) mod 4294967296 - 2147483648 + 32768) mod 65536 - 32768 = (a mod 65536 + 32768) mod 65536 - 32768.
Proof. intros. zlia. Qed.
Lemma half_hi : forall a, 0 <= a < 4294967296 ->
  ((((a + 2147483648) mod 4294967296 - 2147483648) / 65536 + 32768) mod 65536 - 32768) = (((a / 65536) mod 65536 + 32768) mod 65536 - 32768).
Proof. intros. zlia. Qed.

Lemma xc_W07_mm_packs_epi16 : forall (X0 : list Z) (X1 : list Z), Zlength X0 = 4 -> X86Lib.Xtac.lanes_ok X0 -> Zlength X1 = 4 -> X86Lib.Xtac.lanes_ok X1 -> X86Contracts.X86Lists.x86_packs_epi16_list X0 X1 = X86Lib.X86Lib.x86_mm_packs_epi16 X0 X1.
Proof.
intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_packs_epi16_list X86Contracts.X86Lists.agen X86Contracts.X86Lists.xs X86Contracts.X86Lists.xu X86Contracts.X86Lanes.x86_packs_epi16 PreluSpec.PreluCore.wrap32 PreluSpec.PreluCore.sat8 X86Contracts.X86Lanes.x86_half X86Contracts.X86Lanes.x86_le32 PreluSpec.PreluCore.clampZ X86Contracts.X86Lanes.wrap16 X86Lib.X86Lib.x86_mm_packs_epi16 X86Lib.X86Base.agen X86Lib.X86Base.half X86Lib.X86Base.sat8 X86Lib.X86Base.pk4 X86Lib.X86Base.s16].
apply map_ext_in; intros j Hj.
simpl in Hj.
repeat match goal with H : _ \/ _ |- _ => destruct H end.
all: first [ contradiction | (subst; repeat rewrite Z.shiftr_div_pow2 by zlia; xcomp; xnorm; repeat rewrite half_lo; repeat (rewrite half_hi by lia); rewrite wrap_sum by (repeat split; apply Z.mod_pos_bound; lia); reflexivity) ].
Qed.
