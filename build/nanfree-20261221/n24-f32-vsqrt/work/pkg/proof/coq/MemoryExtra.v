From Coq Require Import ZArith List String Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Lemma merge_output : forall p k n Y B,
 0 <= k -> 0 <= n ->
 FloatArray.full p k Y ** FloatArray.full (p+k*4) n B |-- FloatArray.full p (k+n) (Y++B).
Proof.
 intros p k n Y B Hk Hn.
 pose proof (FloatArray.full_merge_to_full p k (k+n) Y B ltac:(lia)) as H.
 replace (k+n-k) with n in H by lia. exact H.
Qed.
Lemma all_to_input : forall p n X,
 FloatArray.mixed_full p n (some_all X) |-- FloatArray.full p n X.
Proof. intros. unfold some_all. apply FloatArray.mixed_full_to_full. Qed.
Ltac fsep_apply H :=
  (let h := fresh "Hlemma" in pose proof H as h;
   set_String_name;
   let rec find_lemmapre_rec h :=
    (lazymatch type of h with
     | forall x:?T, _ => lazymatch type of T with
                         | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                         | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                         end
     | ?T -> _ => lazymatch type of T with
                  | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                  | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                  end
     | ?P |-- ?Q => match type of h with
                    | ?P |-- _ => let L := (sepconlistasrts P) in sep_apply_L L h; clear h
                    end
     | ?P --||-- ?Q => find_lemmapre_rec (P |-- Q)
     end) in find_lemmapre_rec h) ; sepcon_assoc_change ; subst_all_strings.

From C24 Require Import Blocks.
Lemma store_all_slice : forall V, sublist 0 4(n_vst1q_f32 V)=n_vst1q_f32 V.
Proof. reflexivity. Qed.
