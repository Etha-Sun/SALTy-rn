From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export FrameSupport.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma array_address_transport : forall(f:Z->Assertion)p q,p=q->f p|--f q.
Proof. intros f p q ->;apply derivable1_refl. Qed.
Ltac transport_leaf p p2 source target f :=
 first[constr_eq p p2|
 let H:=fresh "Haddress" in assert(H:p2=p)by(timeout 5(csimpl;reflexivity));
 lazymatch goal with |-?P |--?Q=>
 eapply(derivable1_trans P (source ** _) Q);[pull_cell source|];
 lazymatch goal with |- _ ** ?rest |-- _ =>
 eapply(derivable1_trans _ (target ** rest) _);
 [apply derivable1_sepcon_mono;[exact(array_address_transport f p2 p H)|apply derivable1_refl]|]
 end end].
Ltac align_array_leaf target := first[
 lazymatch goal with |-?P|--_=>
 lazymatch target with
 | UIntArray.undef_full ?p ?n=>multimatch P with context[UIntArray.undef_full ?p2 ?n2]=>
 constr_eq n n2;
 let source:=constr:(UIntArray.undef_full p2 n2)in
 let f:=constr:(fun z=>UIntArray.undef_full z n)in
 transport_leaf p p2 source target f
 end
 | UCharArray.undef_full ?p ?n=>multimatch P with context[UCharArray.undef_full ?p2 ?n2]=>
 constr_eq n n2;
 let source:=constr:(UCharArray.undef_full p2 n2)in
 let f:=constr:(fun z=>UCharArray.undef_full z n)in
 transport_leaf p p2 source target f
 end
 | UIntArray.full ?p ?n ?xs=>multimatch P with context[UIntArray.full ?p2 ?n2 ?xs2]=>
 constr_eq n n2;constr_eq xs xs2;
 let source:=constr:(UIntArray.full p2 n2 xs2)in
 let f:=constr:(fun z=>UIntArray.full z n xs)in
 transport_leaf p p2 source target f
 end
 | UCharArray.full ?p ?n ?xs=>multimatch P with context[UCharArray.full ?p2 ?n2 ?xs2]=>
 constr_eq n n2;constr_eq xs xs2;
 let source:=constr:(UCharArray.full p2 n2 xs2)in
 let f:=constr:(fun z=>UCharArray.full z n xs)in
 transport_leaf p p2 source target f
 end
 | FloatArray.full ?p ?n ?xs=>multimatch P with context[FloatArray.full ?p2 ?n2 ?xs2]=>
 constr_eq n n2;constr_eq xs xs2;
 let source:=constr:(FloatArray.full p2 n2 xs2)in
 let f:=constr:(fun z=>FloatArray.full z n xs)in
 transport_leaf p p2 source target f
 end
 end end|idtac].
Ltac align_array_leaves l := lazymatch l with nil=>idtac|cons(norm_asrt ?x)?xs=>align_array_leaf x;align_array_leaves xs end.
Ltac align_arrays :=match goal with|-_|--?Q=>let r:=All_listasrts Q in align_array_leaves r end.
