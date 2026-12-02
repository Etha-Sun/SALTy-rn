(* Complete read/output heap construction, including symbolic field addresses. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C04Spec Require Import Model CounterexampleWitness.
From C04Witness Require Import FiniteHeap Certificates.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma ro_constant_output : forall W,
 ro_data(map(fun p=>(p,of32 0))W)=out_data W initial.
Proof. induction W;cbn[map ro_data out_data initial];congruence. Qed.
Lemma out_map_constant : forall t,out_map t=map(fun p=>(p,of32 0))(owned t).
Proof. intros;unfold owned,out_map,block;rewrite map_map;reflexivity. Qed.
Theorem symbolic_heap : forall a b,
 isvalidptr_float a->isvalidptr_float b->(a+4<=b\/b+4<=a)->
 exists h:model,(ro_data(read_map(slot a b)a b)**out_data(owned(slot a b))initial)h.
Proof.
 intros a b Ha Hb Hdisj;destruct(slot_free a b)as[Ht Hfree].
 assert(Hne:a<>b)by lia.
 destruct(finite_ro_nonempty (read_map(slot a b)a b++out_map(slot a b))
 (full_nodup _ _ _ Ht Hfree Hne)(full_valid _ _ _ Ht Ha Hb))as[h Hheap].
 exists h;pose proof(proj1(ro_data_app (read_map(slot a b)a b)(out_map(slot a b))))as Happ.
 apply Happ in Hheap;rewrite out_map_constant,ro_constant_output in Hheap;exact Hheap.
Qed.
Theorem actual_eval_symbolic_heap : forall p,cex_field_distinct p->
 exists h:model,
 (ro_data(read_map(slot(cex_min_addr p)(cex_max_addr p))(cex_min_addr p)(cex_max_addr p))**
 out_data(owned(slot(cex_min_addr p)(cex_max_addr p)))initial)h.
Proof. intros p[Ha[Hb Hd]];apply symbolic_heap;assumption. Qed.
Print Assumptions symbolic_heap.
Print Assumptions actual_eval_symbolic_heap.
