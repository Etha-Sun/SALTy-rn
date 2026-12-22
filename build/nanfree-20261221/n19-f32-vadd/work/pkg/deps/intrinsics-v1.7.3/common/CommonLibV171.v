(* CommonLibV171: v1.7.1 addition to the ISA-independent helper library: the explicit conversion of a 64-bit unsigned value to a 64-bit signed
   type, `(long long) (unsigned long long) x`, as the rule tool v1.23 lowers it to the provider `qcp_conv_u64_s64` (QCP 2.1.4 cannot
   translate the conversion itself: QCP-017).  C11 6.3.1.3p3: a value that cannot be represented gives an implementation-defined result;
   gcc and clang define it as reduction modulo 2^64 (two's complement), which is what every target ISA of the project does.
   Faithfulness: lib/common/check_v171.py compiles the conversion with gcc and clang (x86-64) and runs it under qemu for riscv64, aarch64
   and hexagon; the results are compared bit for bit with this function. *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.

Definition conv_u64_s64 (x : Z) : Z := if x <? 9223372036854775808 then x else x - 18446744073709551616.

Lemma conv_u64_s64_lt : forall x, 0 <= x -> x < 9223372036854775808 -> conv_u64_s64 x = x.
Proof. intros x _ H. unfold conv_u64_s64. apply Z.ltb_lt in H. rewrite H. reflexivity. Qed.
Lemma conv_u64_s64_ge : forall x, 9223372036854775808 <= x -> x < 18446744073709551616 -> conv_u64_s64 x = x - 18446744073709551616.
Proof. intros x H _. unfold conv_u64_s64. apply Z.leb_le in H. rewrite Z.ltb_antisym, H. reflexivity. Qed.
(* the explicit form used by the first version of the request (QCP integer literals stop at 2^63) *)
Lemma conv_u64_s64_disj : forall x, 0 <= x -> x < 18446744073709551616 ->
  (x < 9223372036854775808 /\ conv_u64_s64 x = x) \/
  (9223372036854775808 <= x /\ conv_u64_s64 x = x - 9223372036854775808 - 9223372036854775808).
Proof.
  intros x H0 H1. destruct (Z_lt_ge_dec x 9223372036854775808) as [H | H].
  - left. split; [exact H | apply conv_u64_s64_lt; assumption].
  - right. split; [lia|]. rewrite conv_u64_s64_ge by lia. lia.
Qed.
(* the result is a signed 64-bit value, and the conversion is the identity modulo 2^64 *)
Lemma conv_u64_s64_range : forall x, 0 <= x -> x < 18446744073709551616 -> -9223372036854775808 <= conv_u64_s64 x < 9223372036854775808.
Proof.
  intros x H0 H1. destruct (conv_u64_s64_disj x H0 H1) as [[H H2] | [H H2]]; rewrite H2; lia.
Qed.
Lemma conv_u64_s64_mod : forall x, 0 <= x -> x < 18446744073709551616 -> conv_u64_s64 x mod 18446744073709551616 = x.
Proof.
  intros x H0 H1. destruct (conv_u64_s64_disj x H0 H1) as [[H H2] | [H H2]]; rewrite H2.
  - apply Z.mod_small; lia.
  - replace (x - 9223372036854775808 - 9223372036854775808) with (x - 18446744073709551616) by lia.
    replace (x - 18446744073709551616) with (x + (-1) * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.
