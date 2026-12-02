From Coq Require Export ZArith List Lia.
From SimpleC.SL Require Export SeparationLogic.
From ArgmaxPool Require Export FastFrame.
Import Snaive_C_Rules64.
Local Open Scope sac.
Lemma uint_forget_at : forall p q n V,p=q->UIntArray.full p n V |--UIntArray.undef_full q n.
Proof. intros p q n V ->;apply UIntArray.full_to_undef_full. Qed.
Ltac forget_destination :=
 lazymatch goal with |- ?P |-- ?Q =>
 lazymatch Q with context[UIntArray.undef_full ?p ?n] =>
 multimatch P with context[UIntArray.full ?p2 ?n2 ?V] =>
 constr_eq n n2;
 let H:=fresh "Haddr" in assert(H:p2=p)by(timeout 5(csimpl;reflexivity));
 let q:=constr:(UIntArray.full p2 n V)in
 eapply(derivable1_trans P (q ** _) Q);[pull_cell q|];
 lazymatch goal with |- _ ** ?Rest |-- _ =>
 eapply(derivable1_trans _ (UIntArray.undef_full p n ** Rest) _);
 [apply derivable1_sepcon_mono;[apply uint_forget_at;exact H|apply derivable1_refl]|]
 end
 end end end.
