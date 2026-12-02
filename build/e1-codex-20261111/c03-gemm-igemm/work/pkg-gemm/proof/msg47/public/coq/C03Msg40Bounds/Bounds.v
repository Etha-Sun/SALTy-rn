From Coq Require Import ZArith Lia.
From C03Gemm Require Import ProbeGeometry.
Local Open Scope Z_scope.
Lemma output_cursor64 : forall mr n kc sa sc ba bw bc bp row col,
 0<=n ->1<=mr ->probe_geometry mr n kc sa sc ba bw bc bp ->
 0<=row<mr ->0<=col<=n ->0<=bc+row*sc+4*col<2^64.
Proof.
 intros mr n kc sa sc ba bw bc bp row col HN HMR G HR HC.
 unfold probe_geometry in G;repeat match goal with H:_ /\ _|-_=>destruct H end.
 assert(HMul:row*sc<=(mr-1)*sc)by(apply Z.mul_le_mono_nonneg_r;lia).
 change(0<=bc+row*sc+4*col<18446744073709551616);nia.
Qed.
Lemma input_cursor64 : forall mr n kc sa sc ba bw bc bp row off,
 0<=kc ->1<=mr ->probe_geometry mr n kc sa sc ba bw bc bp ->
 0<=row<mr ->0<=off<=kc ->0<=ba+row*sa+off<2^64.
Proof.
 intros mr n kc sa sc ba bw bc bp row off HK HMR G HR HC.
 unfold probe_geometry in G;repeat match goal with H:_ /\ _|-_=>destruct H end.
 assert(HMul:row*sa<=(mr-1)*sa)by(apply Z.mul_le_mono_nonneg_r;lia).
 change(0<=ba+row*sa+off<18446744073709551616);nia.
Qed.
Lemma tile_stride64 : forall mr n kc sa sc ba bw bc bp,
 0<n ->0<=kc ->probe_geometry mr n kc sa sc ba bw bc bp ->
 0<=8+8*(kc÷4)<2^64.
Proof.
 intros mr n kc sa sc ba bw bc bp HN HK G.
 unfold probe_geometry in G;repeat match goal with H:_ /\ _|-_=>destruct H end.
 rewrite Z.quot_div_nonneg by lia.
 assert(HP:1<=(n+7)/8)by(apply Z.div_le_lower_bound;lia).
 assert(HD:0<=kc/4)by(apply Z.div_pos;lia).
 assert(HWeight:32*(kc/4+1)<=32*((n+7)/8)*(kc/4+1))by nia.
 change(0<=8+8*(kc/4)<18446744073709551616);nia.
Qed.
Lemma aligned_ceil8 : forall x,
 0<=x ->Z.rem x 16=0 ->(x+7)÷8=x÷8.
Proof.
 intros x HX HR;pose proof(Z.quot_rem x 16 ltac:(lia))as E;rewrite HR in E.
 assert(HM:x mod 8=0).
 { replace x with((2*(x÷16))*8)by lia;apply Z.mod_mul;lia. }
 repeat rewrite Z.quot_div_nonneg by lia.
 pose proof(Z.div_mod x 8 ltac:(lia))as ED;rewrite HM in ED.
 remember(x/8)as q;assert(EX:x=q*8)by lia.
 rewrite EX;rewrite Z.div_add_l by lia;change(q+0=q);ring.
Qed.
Print Assumptions output_cursor64.
Print Assumptions input_cursor64.
Print Assumptions tile_stride64.
Print Assumptions aligned_ceil8.
