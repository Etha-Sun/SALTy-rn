(* The stores of the tail blocks (bh & 2: 16 bytes, bh & 1: 8 bytes) of the four columns equal xt_part advanced by n rows. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtX86 XtX86Chain.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtAvx XtAvxCol XtAvxMask XtAvxChain XtAvxStore.
Local Open Scope Z_scope.

Definition xt_ST (M IN U : list Z) (o0 o1 o2 c b n : Z) : list Z :=
  x86_store_bytes_u (xt_lo (xt_net (x86_mm256_maskload_pd_b M IN o0) (x86_mm256_maskload_pd_b M IN o1) (x86_mm256_maskload_pd_b M IN o2) U c) b) (8 * n).

Lemma Zlength_xt_ST : forall M IN U o0 o1 o2 c b n, 0 <= n -> Zlength (xt_ST M IN U o0 o1 o2 c b n) = 8 * n.
Proof. intros. unfold xt_ST. apply Zlength_x86_store_bytes_u. lia. Qed.

Lemma xt_ST_col : forall M IN U g IS irow c b n o0 o1 o2,
  xt_bytes IN = 1 -> 0 <= c < 4 -> xt_mon M c = true -> (b = 0 \/ b = 1) -> 0 <= n <= 2 -> 2 * b + n <= 3 -> Zlength U = 8 ->
  (forall j, 0 <= j < n -> (match 2 * b + j with 0 => o0 | 1 => o1 | _ => o2 end) = 32 * g + (irow + j) * IS) ->
  xt_ST M IN U o0 o1 o2 c b n = xt_col8 IN IS (4 * g + c) irow n.
Proof.
  intros. unfold xt_ST.
  apply (xt_store_lo_col IN M c g IS irow n b o0 o1 o2 U); assumption.
Qed.

Lemma xt_tail_chain : forall IN OLD BW BH IS OS g w irow n b M U o0 o1 o2,
  (BW = 1 \/ 8 * BH <= OS) -> 1 <= BW -> 1 <= BH -> 0 <= OS -> Zlength OLD = xt_nout 8 BW BH OS ->
  0 <= g -> 4 * g < BW -> w = BW - 4 * g -> 0 <= irow -> 1 <= n -> irow + n <= BH -> xt_bytes IN = 1 ->
  (b = 0 \/ b = 1) -> n <= 2 -> 2 * b + n <= 3 -> Zlength U = 8 ->
  (forall c, 0 <= c < 4 -> c < w -> xt_mon M c = true) ->
  (forall j, 0 <= j < n -> (match 2 * b + j with 0 => o0 | 1 => o1 | _ => o2 end) = 32 * g + (irow + j) * IS) ->
  xt_put (xt_put (xt_put (xt_put (xt_part 8 4 IN OLD BW BH IS OS (4 * g) irow)
    (4 * g * OS + xt_al 3 w OS + 8 * irow) (xt_ST M IN U o0 o1 o2 3 b n)) (4 * g * OS + xt_al 2 w OS + 8 * irow) (xt_ST M IN U o0 o1 o2 2 b n))
    (4 * g * OS + xt_al 1 w OS + 8 * irow) (xt_ST M IN U o0 o1 o2 1 b n)) (4 * g * OS + xt_al 0 w OS + 8 * irow) (xt_ST M IN U o0 o1 o2 0 b n)
  = xt_part 8 4 IN OLD BW BH IS OS (4 * g) (irow + n).
Proof.
  intros IN OLD BW BH IS OS g w irow n b M U o0 o1 o2 Hos HBW HBH HOS HL Hg Hgw Hw Hir Hn Hirn Hb Hbb Hn2 Hbn HU Hm Ho.
  apply (xt_chain4 IN OLD BW BH IS OS g w irow n); try assumption; try lia;
    try (intros; rewrite Zlength_xt_ST; lia).
  - apply xt_ST_col; try assumption; try lia. apply Hm; lia.
  - intros H1. apply xt_ST_col; try assumption; try lia. apply Hm; lia.
  - intros H2. apply xt_ST_col; try assumption; try lia. apply Hm; lia.
  - intros H3. apply xt_ST_col; try assumption; try lia. apply Hm; lia.
Qed.
