From Coq Require Import ZArith List Bool.
From SimpleC.SL Require Import FloatLib.
Require Export PackedModel ObservationFacts StridedOutput.
Local Open Scope Z_scope.
Definition native_observedb (a b:fp32) :=
 match fp32_compare a b with Some Eq=>true
 | _=>andb (Binary.is_nan 24 128 a) (Binary.is_nan 24 128 b) end.
Lemma native_observedb_sound : forall a b,
 native_observedb a b=true ->fp_observed a b.
Proof.
 intros a b;unfold native_observedb,fp_observed,fp32_eq.
 destruct(fp32_compare a b) as [c|] eqn:E.
 - destruct c;intro H;try(left;reflexivity);right;apply andb_true_iff;exact H.
 - intro H;right;apply andb_true_iff;exact H.
Qed.
Definition native_cellb a b :=match a,b with
 |None,None=>true |Some x,Some y=>native_observedb x y |_,_=>false end.
Fixpoint native_cellsb (X Y:list output_cell) : bool :=match X,Y with
 |nil,nil=>true |x::xs,y::ys=>andb(native_cellb x y)(native_cellsb xs ys)
 |_,_=>false end.
Lemma native_cellsb_sound : forall X Y,
 native_cellsb X Y=true ->output_related X Y.
Proof.
 induction X as [|x xs IH];intros [|y ys] H;try discriminate;constructor.
 - apply andb_true_iff in H;destruct H as [H _].
   destruct x as [x|];destruct y as [y|];try discriminate;cbn [cell_related];auto.
   apply native_observedb_sound;exact H.
 - apply andb_true_iff in H;apply IH;tauto.
Qed.
Print Assumptions native_cellsb_sound.
