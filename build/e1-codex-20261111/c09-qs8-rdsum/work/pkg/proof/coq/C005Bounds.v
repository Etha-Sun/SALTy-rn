From Coq Require Import ZArith Lia List.
Import ListNotations.
Local Open Scope Z_scope.
Definition sumz (xs:list Z) := fold_right Z.add 0 xs.
Definition byte_values (xs:list Z) := Forall (fun x => -128 <= x <= 127) xs.
Lemma sumz_bounds : forall xs, byte_values xs ->
 -128 * Z.of_nat(length xs) <= sumz xs <= 127 * Z.of_nat(length xs).
Proof.
 intros xs H; induction H; unfold sumz in *; simpl.
 - lia.
 - lia.
Qed.
Lemma C005_any_prefix : forall xs rows init,
 byte_values xs -> Z.of_nat(length xs) <= rows ->
 0 <= rows <= 16777216 -> -2147483648 <= init-128*rows ->
 init+127*rows <= 2147483647 ->
 -2147483648 <= sumz xs <= 2147483647 /\
 -2147483648 <= init+sumz xs <= 2147483647.
Proof. intros; pose proof(sumz_bounds xs H); lia. Qed.
Lemma batch16_safe : forall xs,
 byte_values xs -> Z.of_nat(length xs) <= 252 ->
 -32768 <= sumz xs <= 32767.
Proof. intros; pose proof(sumz_bounds xs H); lia. Qed.
Lemma sumz_app : forall xs ys, sumz(xs++ys)=sumz xs+sumz ys.
Proof. induction xs; intros; unfold sumz in *; simpl; [reflexivity|rewrite IHxs;lia]. Qed.
Lemma regrouping_sum : forall blocks,
 sumz(concat blocks)=sumz(map sumz blocks).
Proof. induction blocks; simpl; [reflexivity|rewrite sumz_app, IHblocks;reflexivity]. Qed.
Lemma C005_batch_count : forall rows,
 1 <= rows <= 16777216 ->
 1 <= (rows+251)/252 <= 66578 /\
 0 <= (rows+251)/252 < 9007199254740992 /\
 0 <= rows+251 <= 18446744073709551615.
Proof.
 intros rows Hr.
 pose proof(Z.div_mod (rows+251) 252 ltac:(lia)) as E.
 pose proof(Z.mod_pos_bound (rows+251) 252 ltac:(lia)) as M.
 lia.
Qed.
Print Assumptions C005_any_prefix.
Print Assumptions batch16_safe.
Print Assumptions regrouping_sum.
Print Assumptions C005_batch_count.
