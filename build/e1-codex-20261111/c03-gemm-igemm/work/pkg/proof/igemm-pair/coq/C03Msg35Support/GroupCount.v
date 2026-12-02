From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma group_count_positive n ks kc:
 0<n ->8<=ks ->4<=kc ->0<(n+7)÷8*(ks÷8*(kc÷4)+1).
Proof.
 intros Hn Hks Hkc.
 rewrite(Z.quot_div_nonneg(n+7)8)by lia.
 assert(0<(n+7)/8)by(apply Z.div_str_pos;lia).
 assert(0<=ks÷8)by(apply Z.quot_pos;lia).
 assert(0<=kc÷4)by(apply Z.quot_pos;lia).
 nia.
Qed.
