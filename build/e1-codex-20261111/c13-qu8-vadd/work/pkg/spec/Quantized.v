From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

Definition c13_round (sh : Z) := 2^(sh-1).
Definition c13_bias (az bz ma mb sh : Z) := -(az*ma+bz*mb)+c13_round sh.
Definition c13_lane (az bz ma mb sh oz lo hi a b : Z) :=
  Z.min hi (Z.max lo (Z.max 0 (Z.min 255
    (((a-az)*ma+(b-bz)*mb+c13_round sh) / 2^sh+oz)))).
Definition c13_values (n az bz ma mb sh oz lo hi : Z) (A B : list Z) : list Z :=
  map (fun j => c13_lane az bz ma mb sh oz lo hi (Znth j A 0) (Znth j B 0))
      (Zseq 0 (Z.to_nat n)).

(* Rectangular over-approximation of valid scalar-init parameters; no valid
   init output is excluded by retaining these bounds instead of correlations. *)
Definition c13_params (az bz ma mb sh oz lo hi : Z) :=
  0<=az<=255 /\ 0<=bz<=255 /\ -2097152<=ma<=2097152 /\ -2097152<=mb<=2097152 /\
  12<=sh<=30 /\ 0<=oz<=255 /\ 0<=lo<=255 /\ 0<=hi<=255.

Lemma c13_acc_bound : forall a b az bz ma mb,
  0<=a<=255 -> 0<=b<=255 -> 0<=az<=255 -> 0<=bz<=255 ->
  -2097152<=ma<=2097152 -> -2097152<=mb<=2097152 ->
  -1069547520 <= (a-az)*ma+(b-bz)*mb <= 1069547520.
Proof. intros. nia. Qed.

Lemma c13_fused_bound : forall az bz ma mb sh,
  0<=az<=255 -> 0<=bz<=255 -> -2097152<=ma<=2097152 -> -2097152<=mb<=2097152 ->
  12<=sh<=30 -> -2147483648 <= c13_bias az bz ma mb sh <= 2147483647.
Proof.
  intros. unfold c13_bias,c13_round.
  assert (0 < 2^(sh-1)) by (apply Z.pow_pos_nonneg; lia).
  assert (2^(sh-1) <= 536870912).
  { change (2^(sh-1) <= 2^29). apply Z.pow_le_mono_r; lia. }
  nia.
Qed.
