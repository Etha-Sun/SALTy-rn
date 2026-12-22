
Arguments AvxL.AvxModel.wb : simpl never.
Arguments X86Lib.X86Base.pk4 : simpl never.
Arguments X86Lib.X86Base.byte : simpl never.

Lemma byte_lo : forall w k, 0 <= w < 18446744073709551616 -> 0 <= k < 4 ->
  X86Lib.X86Base.byte (w mod 4294967296) k = AvxL.AvxModel.wb w k.
Proof.
  intros w k Hw Hk. unfold X86Lib.X86Base.byte, AvxL.AvxModel.wb.
  assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3) as [E|[E|[E|E]]] by lia; subst k; xpow; zlia.
Qed.
Lemma byte_hi : forall w k, 0 <= w < 18446744073709551616 -> 0 <= k < 4 ->
  X86Lib.X86Base.byte ((w / 4294967296) mod 4294967296) k = AvxL.AvxModel.wb w (4 + k).
Proof.
  intros w k Hw Hk. unfold X86Lib.X86Base.byte, AvxL.AvxModel.wb.
  assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3) as [E|[E|[E|E]]] by lia; subst k; xpow; zlia.
Qed.
Lemma pack_lo : forall f0 f1 f2 f3 f4 f5 f6 f7, 0 <= f0 < 256 -> 0 <= f1 < 256 -> 0 <= f2 < 256 -> 0 <= f3 < 256 ->
  0 <= f4 < 256 -> 0 <= f5 < 256 -> 0 <= f6 < 256 -> 0 <= f7 < 256 ->
  (f0 + 256 * f1 + 65536 * f2 + 16777216 * f3 + 4294967296 * f4 + 1099511627776 * f5 + 281474976710656 * f6 + 72057594037927936 * f7) mod 4294967296
  = f0 + 256 * f1 + 65536 * f2 + 16777216 * f3.
Proof. intros. zlia. Qed.
Lemma pack_hi : forall f0 f1 f2 f3 f4 f5 f6 f7, 0 <= f0 < 256 -> 0 <= f1 < 256 -> 0 <= f2 < 256 -> 0 <= f3 < 256 ->
  0 <= f4 < 256 -> 0 <= f5 < 256 -> 0 <= f6 < 256 -> 0 <= f7 < 256 ->
  ((f0 + 256 * f1 + 65536 * f2 + 16777216 * f3 + 4294967296 * f4 + 1099511627776 * f5 + 281474976710656 * f6 + 72057594037927936 * f7) / 4294967296) mod 4294967296
  = f4 + 256 * f5 + 65536 * f6 + 16777216 * f7.
Proof. intros. zlia. Qed.
Ltac xbytes := repeat (rewrite byte_hi by lia); repeat (rewrite byte_lo by lia); simpl Z.add; unfold X86Lib.X86Base.pk4;
  repeat (rewrite pack_hi by zlia); repeat (rewrite pack_lo by zlia).
Ltac xlanes := repeat (apply cons_eq_intro; [ rewrite ?Z.mod_mod by lia; reflexivity | ]); reflexivity.

Lemma xc_W06_mm256_sub_epi8 : forall (X : list Z) (Y : list Z), Zlength X = 4 -> X86Lib.Xtac.lanes64_ok X -> Zlength Y = 4 -> X86Lib.Xtac.lanes64_ok Y -> X86Lib.X86Lib.split64 (AvxL.AvxLists.av_sub8_l X Y) = X86Lib.X86Lib.x86_mm256_sub_epi8 (X86Lib.X86Lib.split64 X) (X86Lib.X86Lib.split64 Y).
Proof.
intros; xdestr; cbv beta delta [AvxL.AvxLists.av_sub8_l AvxL.AvxLists.av_zip2 AvxL.AvxModel.av_sub8 AvxL.AvxModel.pack8 X86Lib.X86Lib.x86_mm256_sub_epi8 X86Lib.X86Lib.split64 X86Lib.X86Base.l_sub_epi8 X86Lib.X86Base.lw2 X86Lib.X86Base.M32 X86Lib.X86Base.lb2 X86Lib.X86Base.agen]; xcomp.
xbytes.
reflexivity.
Qed.
