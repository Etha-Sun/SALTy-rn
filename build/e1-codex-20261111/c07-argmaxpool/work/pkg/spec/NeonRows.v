From Coq Require Import ZArith List Lia.
From ArgmaxPool Require Export NeonPoolEnv.
Local Open Scope Z_scope.
Lemma a_row_real : forall E base j,j<env_rows E-base ->a_row E base j=base+j.
Proof. intros;unfold a_row;destruct(Z.ltb_spec j(env_rows E-base));lia. Qed.
Lemma a_row_pad : forall E base j,env_rows E-base<=j ->a_row E base j=base.
Proof. intros;unfold a_row;destruct(Z.ltb_spec j(env_rows E-base));lia. Qed.
