(* The mask register of the AVX unit: MK = x86_mm256_loadu_si256_i64 xt_masktab (rem ^ 3). Lane c is active iff c <= rem (0 <= rem <= 3).
   (x86_mm256_loadu_si256_i64 is the library function of X86Lib, intrinsics v1.7.3.) *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtI64Mask XtAvxCol.
Local Open Scope Z_scope.

Definition xt_MK (rem : Z) : list Z := x86_mm256_loadu_si256_i64 xt_masktab (Z.lxor rem 3).

Lemma xt_mon_MK : forall rem c, 0 <= rem <= 3 -> 0 <= c < 4 -> xt_mon (xt_MK rem) c = (c <=? rem).
Proof.
  intros rem c Hr Hc.
  assert (Hr' : rem = 0 \/ rem = 1 \/ rem = 2 \/ rem = 3) by lia.
  assert (Hc' : c = 0 \/ c = 1 \/ c = 2 \/ c = 3) by lia.
  destruct Hr' as [-> | [-> | [-> | ->]]]; destruct Hc' as [-> | [-> | [-> | ->]]]; vm_compute; reflexivity.
Qed.

Lemma xt_ok_MK : forall rem i n, 0 <= rem <= 3 -> 0 <= i -> i + 8 * rem + 8 <= n -> x86_maskload_pd_ok (xt_MK rem) i n.
Proof.
  intros rem i n Hr Hi Hn q Hq Ht.
  assert (Hm : xt_mon (xt_MK rem) q = true) by exact Ht.
  rewrite xt_mon_MK in Hm by lia.
  apply Z.leb_le in Hm. lia.
Qed.

Lemma Zlength_MK : forall rem, 0 <= rem <= 3 -> Zlength (xt_MK rem) = 8.
Proof.
  intros rem Hr. unfold xt_MK, x86_mm256_loadu_si256_i64. apply Zlength_agen. lia.
Qed.
