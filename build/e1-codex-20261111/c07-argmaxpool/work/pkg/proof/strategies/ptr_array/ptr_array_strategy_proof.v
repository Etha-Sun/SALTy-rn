From Coq Require Import ZArith Bool List String Lia.
From SimpleC.SL Require Import SeparationLogic.
From PtrStrategy Require Import ptr_array_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope string.
Lemma ptr_array_strategy1_correctness : ptr_array_strategy1.
Proof.
 pre_process_default. prop_apply PtrArray.full_length. Intros.
 sep_apply (PtrArray.full_split_to_missing_i p i); [ | tauto].
 entailer!. Intros_r v. pre_process_default. entailer!. subst. entailer!.
Qed.
Lemma ptr_array_strategy2_correctness : ptr_array_strategy2.
Proof.
 pre_process_default. simpl.
 prop_apply PtrArray.missing_i_length. Intros.
 pose proof (PtrArray.missing_i_merge_to_full p i n (Znth i l 0) l ltac:(lia)) as Hm.
 assert (Hr : PtrArray.missing_i p i 0 n l ** (p+i*Arch64.ptr_size_Z) # Ptr |-> Znth i l 0 |-- PtrArray.full p n (replace_Znth i (Znth i l 0) l)).
 { eapply derivable1_trans; [ |exact Hm]. apply derivable1_sepcon_comm. }
 eapply derivable1_trans; [exact Hr|].
 rewrite replace_Znth_Znth by (rewrite Zlength_correct; lia). entailer!.
Qed.
Lemma ptr_array_strategy4_correctness : ptr_array_strategy4.
Proof. pre_process_default. Intros; subst; entailer!. Qed.
Lemma ptr_array_strategy5_correctness : ptr_array_strategy5.
Proof. pre_process_default. Qed.
Lemma ptr_array_strategy6_correctness : ptr_array_strategy6.
Proof.
 pre_process_default. prop_apply PtrArray.full_length. Intros.
 sep_apply (PtrArray.full_split_to_missing_i p 0 n l 0); [ | lia].
 unfold StorePtrAsElement.storeA. simpl. rewrite Z.add_0_r.
 entailer!. Intros_r v. pre_process_default. entailer!. subst. entailer!.
Qed.
Lemma ptr_array_strategy7_correctness : ptr_array_strategy7.
Proof.
 pre_process_default. simpl.
 prop_apply PtrArray.missing_i_length. Intros.
 pose proof (PtrArray.missing_i_merge_to_full p 0 n (Znth 0 l 0) l ltac:(lia)) as Hm.
 cbn in Hm. rewrite Z.add_0_r in Hm.
 assert (Hr : PtrArray.missing_i p 0 0 n l ** p # Ptr |-> Znth 0 l 0 |-- PtrArray.full p n (replace_Znth 0 (Znth 0 l 0) l)).
 { eapply derivable1_trans; [ |exact Hm]. apply derivable1_sepcon_comm. }
 eapply derivable1_trans; [exact Hr|].
 rewrite replace_Znth_Znth by (rewrite Zlength_correct; lia). entailer!.
Qed.
