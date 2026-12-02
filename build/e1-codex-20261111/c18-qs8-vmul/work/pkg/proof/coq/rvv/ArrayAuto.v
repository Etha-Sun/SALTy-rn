From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Public Require Import Layout.
From Qs8Public Require Import Auto NewAuto.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma c18_undef_split : forall p n m,
 0 <= m <= n -> CharArray.undef_full p n |--
 CharArray.undef_full p m ** CharArray.undef_full (p+m) (n-m).
Proof.
 intros p n m H.
 pose proof (CharArray.undef_full_split_to_undef_full p m n H) as S.
 cbn [StoreCharAsElement.sizeA sizeof_front_end_type] in S.
 rewrite ?Z.mul_1_r in S. exact S.
Qed.
Ltac c18_array_close :=
 match goal with
 | |- CharArray.undef_full ?p ?n |-- CharArray.undef_full ?q ?m ** CharArray.undef_full ?r ?u =>
   replace q with p by lia; replace r with (p+m) by lia; replace u with (n-m) by lia;
   apply c18_undef_split; lia
 end.
Ltac c18_full_undef :=
 match goal with
 | |- ?LH |-- ?RH => match RH with context [UCharArray.undef_full ?p ?n] =>
      match LH with context [UCharArray.full p n ?v] => sep_apply (UCharArray.full_to_undef_full p n v) end end
 end.
Ltac c18_skip_cases :=
 repeat match goal with
 | H : context [Z.eqb ?z (-128)] |- _ => destruct (Z.eqb_spec z (-128)); simpl in *
 | H : context [Z.eqb ?z 127] |- _ => destruct (Z.eqb_spec z 127); simpl in *
 | |- context [Z.eqb ?z (-128)] => destruct (Z.eqb_spec z (-128)); simpl in *
 | |- context [Z.eqb ?z 127] => destruct (Z.eqb_spec z 127); simpl in *
 end.
Ltac c18_final := intros; subst; c18_norm; subst; c18_layout;
 entailer!; c18_norm; subst;
 first [solve [congruence] | solve [lia] | solve [apply Zlength_nonneg] |
        solve [reflexivity] | solve [c18_array_close] | solve [c18_full_undef; cancel]].
Print Assumptions c18_undef_split.
