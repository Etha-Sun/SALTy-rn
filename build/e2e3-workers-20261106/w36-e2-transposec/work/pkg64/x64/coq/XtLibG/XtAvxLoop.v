(* The four 32-byte stores of one strip of the 4-row loop equal xt_part advanced by four rows. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtX86 XtX86Chain.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtAvx XtAvxCol XtAvxMask XtAvxChain XtAvxStore.
Local Open Scope Z_scope.

Definition xt_S32 (M IN : list Z) (g IS irow c : Z) : list Z :=
  x86_store_bytes_u (xt_net (x86_mm256_maskload_pd_b M IN (32 * g + irow * IS + 0 * IS)) (x86_mm256_maskload_pd_b M IN (32 * g + irow * IS + 1 * IS))
                            (x86_mm256_maskload_pd_b M IN (32 * g + irow * IS + 2 * IS)) (x86_mm256_maskload_pd_b M IN (32 * g + irow * IS + 3 * IS)) c) 32.

Lemma xt_S32_col : forall M IN g IS irow c, xt_bytes IN = 1 -> 0 <= c < 4 -> xt_mon M c = true -> xt_S32 M IN g IS irow c = xt_col8 IN IS (4 * g + c) irow 4.
Proof.
  intros M IN g IS irow c Hb Hc Hm. unfold xt_S32.
  apply (xt_store32_col IN M c g IS irow _ _ _ _ Hb Hc Hm); ring.
Qed.

Lemma Zlength_xt_S32 : forall M IN g IS irow c, Zlength (xt_S32 M IN g IS irow c) = 32.
Proof. intros. unfold xt_S32. apply Zlength_x86_store_bytes_u. lia. Qed.

Lemma xt_loop_chain : forall IN OLD BW BH IS OS g w irow M,
  (BW = 1 \/ 8 * BH <= OS) -> 1 <= BW -> 1 <= BH -> 0 <= OS -> Zlength OLD = xt_nout 8 BW BH OS ->
  0 <= g -> 4 * g < BW -> w = BW - 4 * g -> 0 <= irow -> irow + 4 <= BH -> xt_bytes IN = 1 ->
  (forall c, 0 <= c < 4 -> c < w -> xt_mon M c = true) ->
  xt_put (xt_put (xt_put (xt_put (xt_part 8 4 IN OLD BW BH IS OS (4 * g) irow)
    (4 * g * OS + xt_al 3 w OS + 8 * irow) (xt_S32 M IN g IS irow 3)) (4 * g * OS + xt_al 2 w OS + 8 * irow) (xt_S32 M IN g IS irow 2))
    (4 * g * OS + xt_al 1 w OS + 8 * irow) (xt_S32 M IN g IS irow 1)) (4 * g * OS + xt_al 0 w OS + 8 * irow) (xt_S32 M IN g IS irow 0)
  = xt_part 8 4 IN OLD BW BH IS OS (4 * g) (irow + 4).
Proof.
  intros IN OLD BW BH IS OS g w irow M Hos HBW HBH HOS HL Hg Hgw Hw Hir Hirn Hb Hm.
  apply (xt_chain4 IN OLD BW BH IS OS g w irow 4); try assumption; try lia;
    try (intros; apply Zlength_xt_S32 || (rewrite Zlength_xt_S32; lia)).
  - apply xt_S32_col; [assumption | lia | apply Hm; lia].
  - intros H1. apply xt_S32_col; [assumption | lia | apply Hm; lia].
  - intros H2. apply xt_S32_col; [assumption | lia | apply Hm; lia].
  - intros H3. apply xt_S32_col; [assumption | lia | apply Hm; lia].
Qed.
