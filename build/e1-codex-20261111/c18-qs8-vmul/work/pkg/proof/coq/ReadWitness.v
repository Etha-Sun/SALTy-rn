From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Model Require Import MemoryModel BorrowWindow KernelModel KernelCounterexample ComparatorModel.
Import Snaive_C_Rules64 ListNotations.
Local Open Scope Z_scope.
Definition qs8_alias_witness_map : RDMap := fun p=>if andb(65536<=?p)(p<?65544) then Some 1 else None.
Lemma qs8_alias_witness_typed : rd_typed qs8_alias_witness_map.
Proof.
 intros p[v H]. unfold qs8_alias_witness_map in H.
 destruct(andb(65536<=?p)(p<?65544))eqn:E;inversion H;subst v.
 unfold rd_get,qs8_alias_witness_map. rewrite E. lia.
Qed.
Lemma qs8_alias_witness_window : rd_window qs8_alias_witness_map 65536 8.
Proof.
 intros i Hi. exists 1. unfold qs8_alias_witness_map.
 assert(E1:(65536<=?65536+i)=true) by(apply Z.leb_le;lia).
 assert(E2:(65536+i<?65544)=true) by(apply Z.ltb_lt;lia). now rewrite E1,E2.
Qed.
Lemma qs8_alias_witness_read : qs8_rd_values 1 qs8_alias_witness_map 65536=[1].
Proof. vm_compute;reflexivity. Qed.
Lemma qs8_alias_witness_heap : exists h,rd_mem qs8_alias_witness_map h.
Proof.
 apply rd_mem_witness. intros p v H. unfold qs8_alias_witness_map in H.
 destruct(andb(65536<=?p)(p<?65544))eqn:E;inversion H;subst v.
 apply Bool.andb_true_iff in E. destruct E as[E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
 split;[unfold isvalidptr_char,addr_max_unsigned;cbn;lia|lia].
Qed.
Theorem qs8_alias_counterexample :
 rd_window qs8_alias_witness_map 65536 (1+7) /\
 qs8_cmp_result 0
 (qs8_neon_list 0 0 qs8_witness_scale 1 (-128) 127 (qs8_rd_values 1 qs8_alias_witness_map 65536)(qs8_rd_values 1 qs8_alias_witness_map 65536))
 (qs8_rvv_list 0 0 qs8_witness_scale 1 (-128) 127 (qs8_rd_values 1 qs8_alias_witness_map 65536)(qs8_rd_values 1 qs8_alias_witness_map 65536)).
Proof. split;[exact qs8_alias_witness_window|rewrite qs8_alias_witness_read;exact qs8_comparator_witness]. Qed.
Print Assumptions qs8_alias_witness_heap.
Print Assumptions qs8_alias_counterexample.
From VektoRvv Require Import RvvModel.
Lemma qs8_witness_vsl : forall N,0<N ->vsl_ok N(fun a=>Z.min a N).
Proof.
 intros N HN a Ha. unfold vsetvl_rel.
 destruct(Z_le_dec a N).
 - left. split;[assumption|apply Z.min_l;assumption].
 - rewrite Z.min_r by lia. destruct(Z_lt_dec a(2*N));[right;left|right;right];lia.
Qed.
Theorem qs8_public_pure_witness : forall N,0<N ->
 vsl_ok N(fun a=>Z.min a N) /\
 0<1 /\ 1 mod sizeof(CHAR)=0 /\
 65536<>0 /\65552<>0 /\65568<>0 /\65584<>0 /\
 -128<=0<=127 /\ -32768<=1<=32767 /\-128<= -128<=127 /\-128<=127<=127 /\
 rd_window qs8_alias_witness_map 65536 (1+7) /\
 rd_typed qs8_alias_witness_map /\
 (exists h,rd_mem qs8_alias_witness_map h) /\
 qs8_cmp_result 0 (qs8_neon_list 0 0 qs8_witness_scale 1 (-128) 127 [1][1])
 (qs8_rvv_list 0 0 qs8_witness_scale 1 (-128) 127 [1][1]).
Proof.
 intros N HN. split;[apply qs8_witness_vsl;assumption|]. rewrite sizeof_char.
 repeat split;try lia;try exact qs8_alias_witness_typed;try exact qs8_alias_witness_window;
 try exact qs8_alias_witness_heap;try exact qs8_comparator_witness.
 all:pose proof(qs8_alias_witness_typed p H);lia.
Qed.
Print Assumptions qs8_public_pure_witness.
