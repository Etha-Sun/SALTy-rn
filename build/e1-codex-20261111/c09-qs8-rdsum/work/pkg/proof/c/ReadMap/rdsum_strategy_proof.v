From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From Qs8Rdsum Require Import MemoryModel ArrayWindow.
From RdsumStrategies Require Import rdsum_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope string.
Ltac rdsum_norm_addr := repeat match goal with
 | |- context[?p + 2 * ?i * 1] => replace (p+2*i*1) with (p+i*2) by lia
 end.
Lemma rdsum_strategy1_correctness : rdsum_strategy1.
Proof. pre_process_default. sep_apply (rd_read_open M0 p n ltac:(lia) ltac:(assumption)); cancel. pre_process_default. Intros_p Hx. Intros_p Hw. Intros_p Heq. subst L. entailer!. Qed.
Print Assumptions rdsum_strategy1_correctness.
Lemma rdsum_strategy2_correctness : rdsum_strategy2.
Proof. pre_process_default. sep_apply (rd_read_close M0 p n); entailer!. Qed.
Print Assumptions rdsum_strategy2_correctness.
Lemma rdsum_strategy10_correctness : rdsum_strategy10.
Proof. pre_process_default. Intros. subst. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy10_correctness.
Lemma rdsum_strategy11_correctness : rdsum_strategy11.
Proof. pre_process_default. subst. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy11_correctness.
Lemma rdsum_strategy12_correctness : rdsum_strategy12.
Proof. pre_process_default. subst q. sep_apply (IntArray.full_split_to_full p m n l ltac:(lia)). sep_apply IntArray.full_to_undef_full. unfold StoreIntAsElement.sizeA. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy12_correctness.
Lemma rdsum_strategy13_correctness : rdsum_strategy13.
Proof. pre_process_default. subst. pose proof (IntArray.full_merge_to_full p n1 (n1+n2) l1 l2 ltac:(lia)) as E. replace(n1+n2-n1) with n2 in E by lia. unfold StoreIntAsElement.sizeA in E. sep_apply E. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy13_correctness.
Lemma rdsum_strategy14_correctness : rdsum_strategy14.
Proof. pre_process_default. Intros. subst. rewrite IntArray.full_empty. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy14_correctness.
Lemma rdsum_strategy15_correctness : rdsum_strategy15.
Proof. pre_process_default. subst. rewrite IntArray.undef_full_empty. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy15_correctness.
Lemma rdsum_strategy16_correctness : rdsum_strategy16.
Proof. pre_process_default. subst q. sep_apply (IntArray.full_split_to_full p m n l ltac:(lia)). unfold StoreIntAsElement.sizeA. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy16_correctness.
Lemma rdsum_strategy17_correctness : rdsum_strategy17.
Proof. pre_process_default. prop_apply IntArray.full_Zlength. entailer!. Qed.
Print Assumptions rdsum_strategy17_correctness.
Lemma rdsum_strategy18_correctness : rdsum_strategy18.
Proof. pre_process_default. subst n. prop_apply (IntArray.full_Zlength p 0 l). Intros_p Hlen. assert(l=nil)as ->. { destruct l;[reflexivity|rewrite Zlength_cons in Hlen;pose proof(Zlength_nonneg l);lia]. } rewrite IntArray.full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy18_correctness.
Lemma rdsum_strategy19_correctness : rdsum_strategy19.
Proof. pre_process_default. subst n. rewrite IntArray.undef_full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy19_correctness.
Lemma rdsum_strategy20_correctness : rdsum_strategy20.
Proof. pre_process_default. Intros. subst. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy20_correctness.
Lemma rdsum_strategy21_correctness : rdsum_strategy21.
Proof. pre_process_default. subst. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy21_correctness.
Lemma rdsum_strategy22_correctness : rdsum_strategy22.
Proof. pre_process_default. sep_apply (UIntArray.full_split_to_full p m n l ltac:(lia)). sep_apply UIntArray.full_to_undef_full. unfold StoreUIntAsElement.sizeA. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy22_correctness.
Lemma rdsum_strategy23_correctness : rdsum_strategy23.
Proof. pre_process_default. subst. pose proof (UIntArray.full_merge_to_full p n1 (n1+n2) l1 l2 ltac:(lia)) as E. replace(n1+n2-n1) with n2 in E by lia. unfold StoreUIntAsElement.sizeA in E. sep_apply E. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy23_correctness.
Lemma rdsum_strategy24_correctness : rdsum_strategy24.
Proof. pre_process_default. Intros. subst. rewrite UIntArray.full_empty. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy24_correctness.
Lemma rdsum_strategy25_correctness : rdsum_strategy25.
Proof. pre_process_default. subst. rewrite UIntArray.undef_full_empty. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy25_correctness.
Lemma rdsum_strategy26_correctness : rdsum_strategy26.
Proof. pre_process_default. sep_apply (UIntArray.full_split_to_full p m n l ltac:(lia)). unfold StoreUIntAsElement.sizeA. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy26_correctness.
Lemma rdsum_strategy27_correctness : rdsum_strategy27.
Proof. pre_process_default. prop_apply UIntArray.full_Zlength. entailer!. Qed.
Print Assumptions rdsum_strategy27_correctness.
Lemma rdsum_strategy28_correctness : rdsum_strategy28.
Proof. pre_process_default. subst n. prop_apply (UIntArray.full_Zlength p 0 l). Intros_p Hlen. assert(l=nil)as ->. { destruct l;[reflexivity|rewrite Zlength_cons in Hlen;pose proof(Zlength_nonneg l);lia]. } rewrite UIntArray.full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy28_correctness.
Lemma rdsum_strategy29_correctness : rdsum_strategy29.
Proof. pre_process_default. subst n. rewrite UIntArray.undef_full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy29_correctness.
Lemma rdsum_strategy30_correctness : rdsum_strategy30.
Proof. pre_process_default. Intros. subst. rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy30_correctness.
Lemma rdsum_strategy31_correctness : rdsum_strategy31.
Proof. pre_process_default. subst. rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy31_correctness.
Lemma rdsum_strategy32_correctness : rdsum_strategy32.
Proof. pre_process_default. subst q. sep_apply (UShortArray.full_split_to_full p m n l ltac:(lia)). sep_apply UShortArray.full_to_undef_full. unfold StoreUShortAsElement.sizeA. rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy32_correctness.
Lemma rdsum_strategy33_correctness : rdsum_strategy33.
Proof. pre_process_default. subst. pose proof (UShortArray.full_merge_to_full p n1 (n1+n2) l1 l2 ltac:(lia)) as E. replace(n1+n2-n1) with n2 in E by lia. unfold StoreUShortAsElement.sizeA in E. rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; sep_apply E. rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy33_correctness.
Lemma rdsum_strategy34_correctness : rdsum_strategy34.
Proof. pre_process_default. Intros. subst. rewrite UShortArray.full_empty. rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy34_correctness.
Lemma rdsum_strategy35_correctness : rdsum_strategy35.
Proof. pre_process_default. subst. rewrite UShortArray.undef_full_empty. rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy35_correctness.
Lemma rdsum_strategy36_correctness : rdsum_strategy36.
Proof. pre_process_default. subst q. sep_apply (UShortArray.full_split_to_full p m n l ltac:(lia)). unfold StoreUShortAsElement.sizeA. rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy36_correctness.
Lemma rdsum_strategy37_correctness : rdsum_strategy37.
Proof. pre_process_default. prop_apply UShortArray.full_Zlength. entailer!. Qed.
Print Assumptions rdsum_strategy37_correctness.
Lemma rdsum_strategy38_correctness : rdsum_strategy38.
Proof. pre_process_default. subst n. prop_apply (UShortArray.full_Zlength p 0 l). Intros_p Hlen. assert(l=nil)as ->. { destruct l;[reflexivity|rewrite Zlength_cons in Hlen;pose proof(Zlength_nonneg l);lia]. } rewrite UShortArray.full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy38_correctness.
Lemma rdsum_strategy39_correctness : rdsum_strategy39.
Proof. pre_process_default. subst n. rewrite UShortArray.undef_full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy39_correctness.
Lemma rdsum_strategy40_correctness : rdsum_strategy40.
Proof. pre_process_default. Intros. subst. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy40_correctness.
Lemma rdsum_strategy41_correctness : rdsum_strategy41.
Proof. pre_process_default. subst. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy41_correctness.
Lemma rdsum_strategy42_correctness : rdsum_strategy42.
Proof. pre_process_default. subst q. sep_apply (UCharArray.full_split_to_full p m n l ltac:(lia)). sep_apply UCharArray.full_to_undef_full. unfold StoreUCharAsElement.sizeA. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy42_correctness.
Lemma rdsum_strategy43_correctness : rdsum_strategy43.
Proof. pre_process_default. subst. pose proof (UCharArray.full_merge_to_full p n1 (n1+n2) l1 l2 ltac:(lia)) as E. replace(n1+n2-n1) with n2 in E by lia. unfold StoreUCharAsElement.sizeA in E. sep_apply E. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy43_correctness.
Lemma rdsum_strategy44_correctness : rdsum_strategy44.
Proof. pre_process_default. Intros. subst. rewrite UCharArray.full_empty. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy44_correctness.
Lemma rdsum_strategy45_correctness : rdsum_strategy45.
Proof. pre_process_default. subst. rewrite UCharArray.undef_full_empty. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy45_correctness.
Lemma rdsum_strategy46_correctness : rdsum_strategy46.
Proof. pre_process_default. subst q. sep_apply (UCharArray.full_split_to_full p m n l ltac:(lia)). unfold StoreUCharAsElement.sizeA. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy46_correctness.
Lemma rdsum_strategy47_correctness : rdsum_strategy47.
Proof. pre_process_default. prop_apply UCharArray.full_Zlength. entailer!. Qed.
Print Assumptions rdsum_strategy47_correctness.
Lemma rdsum_strategy48_correctness : rdsum_strategy48.
Proof. pre_process_default. subst n. prop_apply (UCharArray.full_Zlength p 0 l). Intros_p Hlen. assert(l=nil)as ->. { destruct l;[reflexivity|rewrite Zlength_cons in Hlen;pose proof(Zlength_nonneg l);lia]. } rewrite UCharArray.full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy48_correctness.
Lemma rdsum_strategy49_correctness : rdsum_strategy49.
Proof. pre_process_default. subst n. rewrite UCharArray.undef_full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy49_correctness.
Lemma rdsum_strategy50_correctness : rdsum_strategy50.
Proof. pre_process_default. Intros. subst. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy50_correctness.
Lemma rdsum_strategy51_correctness : rdsum_strategy51.
Proof. pre_process_default. subst. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy51_correctness.
Lemma rdsum_strategy52_correctness : rdsum_strategy52.
Proof. pre_process_default. subst q. sep_apply (CharArray.full_split_to_full p m n l ltac:(lia)). sep_apply CharArray.full_to_undef_full. unfold StoreCharAsElement.sizeA. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy52_correctness.
Lemma rdsum_strategy53_correctness : rdsum_strategy53.
Proof. pre_process_default. subst. pose proof (CharArray.full_merge_to_full p n1 (n1+n2) l1 l2 ltac:(lia)) as E. replace(n1+n2-n1) with n2 in E by lia. unfold StoreCharAsElement.sizeA in E. sep_apply E. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy53_correctness.
Lemma rdsum_strategy54_correctness : rdsum_strategy54.
Proof. pre_process_default. Intros. subst. rewrite CharArray.full_empty. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy54_correctness.
Lemma rdsum_strategy55_correctness : rdsum_strategy55.
Proof. pre_process_default. subst. rewrite CharArray.undef_full_empty. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy55_correctness.
Lemma rdsum_strategy56_correctness : rdsum_strategy56.
Proof. pre_process_default. subst q. sep_apply (CharArray.full_split_to_full p m n l ltac:(lia)). unfold StoreCharAsElement.sizeA. entailer!; pre_process_default; entailer!. Qed.
Print Assumptions rdsum_strategy56_correctness.
Lemma rdsum_strategy57_correctness : rdsum_strategy57.
Proof. pre_process_default. prop_apply CharArray.full_Zlength. entailer!. Qed.
Print Assumptions rdsum_strategy57_correctness.
Lemma rdsum_strategy58_correctness : rdsum_strategy58.
Proof. pre_process_default. subst n. prop_apply (CharArray.full_Zlength p 0 l). Intros_p Hlen. assert(l=nil)as ->. { destruct l;[reflexivity|rewrite Zlength_cons in Hlen;pose proof(Zlength_nonneg l);lia]. } rewrite CharArray.full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy58_correctness.
Lemma rdsum_strategy59_correctness : rdsum_strategy59.
Proof. pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!. Qed.
Print Assumptions rdsum_strategy59_correctness.
Lemma rdsum_strategy100_correctness : rdsum_strategy100.
Proof. pre_process_default. subst q. pose proof(IntArray.full_merge_to_full p n1 (n1+n2) l1 l2 ltac:(lia))as E. replace(n1+n2-n1)with n2 in E by lia. unfold StoreIntAsElement.sizeA in E. sep_apply E. entailer!;pre_process_default;entailer!. Qed.
Print Assumptions rdsum_strategy100_correctness.
Lemma rdsum_strategy101_correctness : rdsum_strategy101.
Proof. pre_process_default. cbn [poly_store]. pose proof(IntArray.full_split_to_missing_i p 0 n l 0 ltac:(lia))as E. unfold StoreIntAsElement.storeA,StoreIntAsElement.sizeA in E. rewrite sizeof_int in E. replace(p+0*4)with p in E by lia. sep_apply E. entailer!;pre_process_default;entailer!. Intros_r v. apply_sepcon_adjoint. pre_process_default. subst v. entailer!. Qed.
Print Assumptions rdsum_strategy101_correctness.
Lemma rdsum_strategy102_correctness : rdsum_strategy102.
Proof. pre_process_default. cbn [poly_store]. pose proof(IntArray.missing_i_merge_to_full p 0 n v l ltac:(lia))as E. unfold StoreIntAsElement.storeA,StoreIntAsElement.sizeA in E. rewrite sizeof_int in E. replace(p+0*4)with p in E by lia. sep_apply E. entailer!;pre_process_default;entailer!. Qed.
Print Assumptions rdsum_strategy102_correctness.
