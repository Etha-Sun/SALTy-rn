(* FINDING: the W07 contract has no lower bound on the shift count a1 (C `int`); the package function guards only the upper end (Z.shiftr with a negative count is a LEFT shift), the hardware count is unsigned (>= width gives 0) as in the library.  The package precondition does not imply the library precondition 0 <= imm < 256: cex32 is the counterexample (a1 = -1).  The equality below is on the library precondition (need_lp.json). *)
Lemma cex32_xc_W07_mm_srli_epi32 : ~ (forall (X0 : list Z) (a1 : Z), Zlength X0 = 4 -> X86Lib.Xtac.lanes_ok X0 -> X86Contracts.X86Lists.x86_srli_epi32_list X0 a1 = X86Lib.X86Lib.x86_mm_srli_epi32 X0 a1).
Proof. intro H. specialize (H [1;0;0;0] (-1) ltac:(reflexivity) ltac:(unfold X86Lib.Xtac.lanes_ok; repeat constructor; lia)). vm_compute in H. discriminate H. Qed.



Lemma div_le_self : forall x s, 0 <= x -> 0 <= s -> x / 2 ^ s <= x.
Proof.
  intros x s Hx Hs. assert (H1 : 1 <= 2 ^ s) by (rewrite <- (Z.pow_0_r 2); apply Z.pow_le_mono_r; lia).
  apply Z.div_le_upper_bound; [lia|]. nia.
Qed.
Lemma div_nonneg_pow : forall x s, 0 <= x -> 0 <= s -> 0 <= x / 2 ^ s.
Proof. intros x s Hx Hs. apply Z.div_pos; [assumption|apply Z.pow_pos_nonneg; lia]. Qed.
Lemma ws32 : forall a, 0 <= a < 4294967296 -> ((a + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = a.
Proof. intros. zlia. Qed.
Lemma ws32b : forall a s, 0 <= a < 4294967296 -> 0 <= s -> ((a / 2 ^ s + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = a / 2 ^ s.
Proof.
  intros a s Ha Hs. pose proof (div_le_self a s ltac:(lia) Hs). pose proof (div_nonneg_pow a s ltac:(lia) Hs).
  set (q := a / 2 ^ s) in *. zlia.
Qed.
Lemma xc_W07_mm_srli_epi32 : forall (X0 : list Z) (a1 : Z), Zlength X0 = 4 -> X86Lib.Xtac.lanes_ok X0 -> 0 <= a1 < 256 -> X86Contracts.X86Lists.x86_srli_epi32_list X0 a1 = X86Lib.X86Lib.x86_mm_srli_epi32 X0 a1.
Proof.
intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_srli_epi32_list X86Contracts.X86Lists.agen X86Contracts.X86Lists.xs X86Contracts.X86Lists.xu X86Contracts.X86Lanes.x86_srli_epi32 PreluSpec.PreluCore.wrap32 X86Lib.X86Lib.x86_mm_srli_epi32 X86Lib.X86Base.lw1 X86Lib.X86Base.l_srli_epi32 X86Lib.X86Base.agen].
xcomp.
destruct (31 <? a1) eqn:E.
- assert (F : a1 <? 32 = false) by (apply Z.ltb_ge; apply Z.ltb_lt in E; lia). rewrite F. cbv iota. reflexivity.
- apply Z.ltb_ge in E. assert (F : a1 <? 32 = true) by (apply Z.ltb_lt; lia). rewrite F. cbv iota.
  repeat rewrite Z.shiftr_div_pow2 by lia.
  repeat (rewrite ws32b by zlia). repeat (rewrite ws32 by zlia). reflexivity.

Qed.
