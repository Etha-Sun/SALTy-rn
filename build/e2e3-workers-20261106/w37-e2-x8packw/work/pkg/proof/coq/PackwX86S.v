(* Separation-logic lemmas for the KC loops of the x86 unit: the undefined output window is cut into the 32-byte slots that the
   storeu calls consume, and the written slots are merged into the finished prefix.  Addresses are written as [x + j * 1]
   (sizeof(char) = 1 after [fixsz]), as QCP prints them. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From X86Lib Require Import X86Base X86Lib.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwX86K.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma uc_undef_split : forall x n R m, 0 <= n -> 0 <= R -> m = n + R ->
  UCharArray.undef_full x m |-- UCharArray.undef_full x n ** UCharArray.undef_full (x + n * 1) R.
Proof.
  intros x n R m Hn HR Hm. subst m.
  pose proof (UCharArray.undef_full_split_to_undef_full x n (n + R) ltac:(lia)) as H.
  rewrite sizeof_uchar in H. replace (n + R - n) with R in H by lia. exact H.
Qed.

Lemma uc_undef_split' : forall x n R m y, 0 <= n -> 0 <= R -> m = n + R -> y = x + n * 1 ->
  UCharArray.undef_full x m |-- UCharArray.undef_full x n ** UCharArray.undef_full y R.
Proof. intros. subst y. apply uc_undef_split; assumption. Qed.

Lemma uc_undef_split8 : forall x R, 0 <= R ->
  UCharArray.undef_full x (256 + R) |--
  UCharArray.undef_full x 32 ** UCharArray.undef_full (x + 32 * 1) 32 ** UCharArray.undef_full (x + 64 * 1) 32 ** UCharArray.undef_full (x + 96 * 1) 32 **
  UCharArray.undef_full (x + 128 * 1) 32 ** UCharArray.undef_full (x + 160 * 1) 32 ** UCharArray.undef_full (x + 192 * 1) 32 ** UCharArray.undef_full (x + 224 * 1) 32 **
  UCharArray.undef_full (x + 256 * 1) R.
Proof.
  intros x R HR.
  sep_apply (uc_undef_split' x 32 (224 + R) (256 + R) (x + 32 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 32 * 1) 32 (192 + R) (224 + R) (x + 64 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 64 * 1) 32 (160 + R) (192 + R) (x + 96 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 96 * 1) 32 (128 + R) (160 + R) (x + 128 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 128 * 1) 32 (96 + R) (128 + R) (x + 160 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 160 * 1) 32 (64 + R) (96 + R) (x + 192 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 192 * 1) 32 (32 + R) (64 + R) (x + 224 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 224 * 1) 32 R (32 + R) (x + 256 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma uc_undef_split2 : forall x R, 0 <= R ->
  UCharArray.undef_full x (64 + R) |--
  UCharArray.undef_full x 32 ** UCharArray.undef_full (x + 32 * 1) 32 ** UCharArray.undef_full (x + 64 * 1) R.
Proof.
  intros x R HR.
  sep_apply (uc_undef_split' x 32 (32 + R) (64 + R) (x + 32 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 32 * 1) 32 R (32 + R) (x + 64 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma k32_merge : forall pp x d (L A0 A1 A2 A3 A4 A5 A6 A7 : list Z), 0 <= d -> Zlength L = d -> x = pp + d * 1 ->
  Zlength A0 = 32 -> Zlength A1 = 32 -> Zlength A2 = 32 -> Zlength A3 = 32 -> Zlength A4 = 32 -> Zlength A5 = 32 -> Zlength A6 = 32 -> Zlength A7 = 32 ->
  out_pfx pp d L **
  UCharArray.full (x + 224 * 1) 32 A7 ** UCharArray.full (x + 192 * 1) 32 A6 ** UCharArray.full (x + 160 * 1) 32 A5 ** UCharArray.full (x + 128 * 1) 32 A4 **
  UCharArray.full (x + 96 * 1) 32 A3 ** UCharArray.full (x + 64 * 1) 32 A2 ** UCharArray.full (x + 32 * 1) 32 A1 ** UCharArray.full (x + 0 * 1) 32 A0
  |-- out_pfx pp (d + 256) (L ++ A0 ++ A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7).
Proof.
  intros pp x d L A0 A1 A2 A3 A4 A5 A6 A7 Hd HL Hx H0 H1 H2 H3 H4 H5 H6 H7.
  unfold out_pfx.
  sep_apply (uc_merge (x + 192 * 1) (x + 224 * 1) 32 32 A6 A7 ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 160 * 1) (x + 192 * 1) 32 64 A5 (A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 128 * 1) (x + 160 * 1) 32 96 A4 (A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 96 * 1) (x + 128 * 1) 32 128 A3 (A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 64 * 1) (x + 96 * 1) 32 160 A2 (A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 32 * 1) (x + 64 * 1) 32 192 A1 (A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 0 * 1) (x + 32 * 1) 32 224 A0 (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge pp (x + 0 * 1) d 256 L (A0 ++ A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  try rewrite <- !app_assoc.
  entailer!.
Qed.

Lemma k8_merge : forall pp x d (L A0 A1 : list Z), 0 <= d -> Zlength L = d -> x = pp + d * 1 -> Zlength A0 = 32 -> Zlength A1 = 32 ->
  out_pfx pp d L ** UCharArray.full (x + 32 * 1) 32 A1 ** UCharArray.full (x + 0 * 1) 32 A0
  |-- out_pfx pp (d + 64) (L ++ A0 ++ A1).
Proof.
  intros pp x d L A0 A1 Hd HL Hx H0 H1.
  unfold out_pfx.
  sep_apply (uc_merge (x + 0 * 1) (x + 32 * 1) 32 32 A0 A1 ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge pp (x + 0 * 1) d 64 L (A0 ++ A1) ltac:(lia) ltac:(lia) ltac:(lia)).
  try rewrite <- !app_assoc.
  entailer!.
Qed.

Lemma uc_undef_split8m : forall x R m, 0 <= R -> m = 256 + R ->
  UCharArray.undef_full x m |--
  UCharArray.undef_full x 32 ** UCharArray.undef_full (x + 32 * 1) 32 ** UCharArray.undef_full (x + 64 * 1) 32 ** UCharArray.undef_full (x + 96 * 1) 32 **
  UCharArray.undef_full (x + 128 * 1) 32 ** UCharArray.undef_full (x + 160 * 1) 32 ** UCharArray.undef_full (x + 192 * 1) 32 ** UCharArray.undef_full (x + 224 * 1) 32 **
  UCharArray.undef_full (x + 256 * 1) R.
Proof. intros. subst m. apply uc_undef_split8; assumption. Qed.

Lemma uc_undef_split2m : forall x R m, 0 <= R -> m = 64 + R ->
  UCharArray.undef_full x m |--
  UCharArray.undef_full x 32 ** UCharArray.undef_full (x + 32 * 1) 32 ** UCharArray.undef_full (x + 64 * 1) R.
Proof. intros. subst m. apply uc_undef_split2; assumption. Qed.

Lemma Zlength_store32 : forall V, Zlength (x86_store_bytes_u V 32) = 32.
Proof. intros. unfold x86_store_bytes_u. apply Zlength_agen. lia. Qed.

Lemma k32_merge' : forall pp x d (L : list Z) V0 V1 V2 V3 V4 V5 V6 V7, 0 <= d -> Zlength L = d -> x = pp + d * 1 ->
  out_pfx pp d L **
  UCharArray.full (x + 224 * 1) 32 (x86_store_bytes_u V7 32) ** UCharArray.full (x + 192 * 1) 32 (x86_store_bytes_u V6 32) **
  UCharArray.full (x + 160 * 1) 32 (x86_store_bytes_u V5 32) ** UCharArray.full (x + 128 * 1) 32 (x86_store_bytes_u V4 32) **
  UCharArray.full (x + 96 * 1) 32 (x86_store_bytes_u V3 32) ** UCharArray.full (x + 64 * 1) 32 (x86_store_bytes_u V2 32) **
  UCharArray.full (x + 32 * 1) 32 (x86_store_bytes_u V1 32) ** UCharArray.full (x + 0 * 1) 32 (x86_store_bytes_u V0 32)
  |-- out_pfx pp (d + 256) (L ++ x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32 ++ x86_store_bytes_u V2 32 ++ x86_store_bytes_u V3 32 ++
                            x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32).
Proof.
  intros. apply k32_merge; auto; apply Zlength_store32.
Qed.

Lemma k8_merge' : forall pp x d (L : list Z) V0 V1, 0 <= d -> Zlength L = d -> x = pp + d * 1 ->
  out_pfx pp d L ** UCharArray.full (x + 32 * 1) 32 (x86_store_bytes_u V1 32) ** UCharArray.full (x + 0 * 1) 32 (x86_store_bytes_u V0 32)
  |-- out_pfx pp (d + 64) (L ++ x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32).
Proof.
  intros. apply k8_merge; auto; apply Zlength_store32.
Qed.

Lemma uc_keep : forall x n (l : list Z),
  UCharArray.full x n l |-- “ Forall (fun v => 0 <= v < 256) l ” && UCharArray.full x n l.
Proof.
  intros x n l.
  prop_apply (uc_full_facts x n l). Intros.
  destruct H as [HF HL].
  entailer!.
Qed.

(* the same with the first slot written as the base address (after [x + 0 * 1] has been normalised) *)
Lemma k32_merge0 : forall pp x d (L : list Z) V0 V1 V2 V3 V4 V5 V6 V7, 0 <= d -> Zlength L = d -> x = pp + d * 1 ->
  out_pfx pp d L **
  UCharArray.full (x + 224 * 1) 32 (x86_store_bytes_u V7 32) ** UCharArray.full (x + 192 * 1) 32 (x86_store_bytes_u V6 32) **
  UCharArray.full (x + 160 * 1) 32 (x86_store_bytes_u V5 32) ** UCharArray.full (x + 128 * 1) 32 (x86_store_bytes_u V4 32) **
  UCharArray.full (x + 96 * 1) 32 (x86_store_bytes_u V3 32) ** UCharArray.full (x + 64 * 1) 32 (x86_store_bytes_u V2 32) **
  UCharArray.full (x + 32 * 1) 32 (x86_store_bytes_u V1 32) ** UCharArray.full x 32 (x86_store_bytes_u V0 32)
  |-- out_pfx pp (d + 256) (L ++ x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32 ++ x86_store_bytes_u V2 32 ++ x86_store_bytes_u V3 32 ++
                            x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32).
Proof.
  intros pp x d L V0 V1 V2 V3 V4 V5 V6 V7 H0 H1 H2.
  unfold out_pfx.
  pose proof (Zlength_store32 V0) as Z0. pose proof (Zlength_store32 V1) as Z1. pose proof (Zlength_store32 V2) as Z2. pose proof (Zlength_store32 V3) as Z3.
  pose proof (Zlength_store32 V4) as Z4. pose proof (Zlength_store32 V5) as Z5. pose proof (Zlength_store32 V6) as Z6. pose proof (Zlength_store32 V7) as Z7.
  sep_apply (uc_merge (x + 192 * 1) (x + 224 * 1) 32 32 (x86_store_bytes_u V6 32) (x86_store_bytes_u V7 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 160 * 1) (x + 192 * 1) 32 64 (x86_store_bytes_u V5 32) (x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 128 * 1) (x + 160 * 1) 32 96 (x86_store_bytes_u V4 32) (x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 96 * 1) (x + 128 * 1) 32 128 (x86_store_bytes_u V3 32) (x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 64 * 1) (x + 96 * 1) 32 160 (x86_store_bytes_u V2 32) (x86_store_bytes_u V3 32 ++ x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 32 * 1) (x + 64 * 1) 32 192 (x86_store_bytes_u V1 32) (x86_store_bytes_u V2 32 ++ x86_store_bytes_u V3 32 ++ x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge x (x + 32 * 1) 32 224 (x86_store_bytes_u V0 32) (x86_store_bytes_u V1 32 ++ x86_store_bytes_u V2 32 ++ x86_store_bytes_u V3 32 ++ x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge pp x d 256 L (x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32 ++ x86_store_bytes_u V2 32 ++ x86_store_bytes_u V3 32 ++ x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma k8_merge0 : forall pp x d (L : list Z) V0 V1, 0 <= d -> Zlength L = d -> x = pp + d * 1 ->
  out_pfx pp d L ** UCharArray.full (x + 32 * 1) 32 (x86_store_bytes_u V1 32) ** UCharArray.full x 32 (x86_store_bytes_u V0 32)
  |-- out_pfx pp (d + 64) (L ++ x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32).
Proof.
  intros pp x d L V0 V1 H0 H1 H2.
  unfold out_pfx.
  pose proof (Zlength_store32 V0) as Z0. pose proof (Zlength_store32 V1) as Z1.
  sep_apply (uc_merge x (x + 32 * 1) 32 32 (x86_store_bytes_u V0 32) (x86_store_bytes_u V1 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge pp x d 64 L (x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32) ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.
