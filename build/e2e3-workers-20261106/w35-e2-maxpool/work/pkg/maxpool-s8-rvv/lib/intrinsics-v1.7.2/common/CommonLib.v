(* CommonLib: ISA-independent C helper functions of XNNPACK that have a C body (src/xnnpack/unaligned.h).
   These are NOT intrinsics: per the supervisor ruling 6 they live in their own "common helper" library, and per the gate
   rule (minimum requirement 6) their differential test executes the ORIGINAL function bodies (lib/common/difftest). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

Definition cagen {A : Type} (n : Z) (g : Z -> A) : list A := map g (Zseq 0 (Z.to_nat n)).
Definition s8c (x : Z) : Z := (x + 128) mod 256 - 128.
(* little-endian bytes of the low 8n bits of v; the unsigned (UChar array) and signed (Char array) cell views *)
Definition le_bytes_u (v n : Z) : list Z := cagen n (fun k => (v / 256 ^ k) mod 256).
Definition le_bytes_s (v n : Z) : list Z := cagen n (fun k => s8c (v / 256 ^ k)).

Lemma Zlength_cagen : forall {A : Type} n (g : Z -> A), 0 <= n -> Zlength (cagen n g) = n.
Proof. intros A n g H. unfold cagen. rewrite Zlength_correct, length_map, Zseq_length. lia. Qed.
Lemma Zlength_le_bytes_u : forall v n, 0 <= n -> Zlength (le_bytes_u v n) = n.
Proof. intros. apply Zlength_cagen; lia. Qed.
Lemma Zlength_le_bytes_s : forall v n, 0 <= n -> Zlength (le_bytes_s v n) = n.
Proof. intros. apply Zlength_cagen; lia. Qed.
