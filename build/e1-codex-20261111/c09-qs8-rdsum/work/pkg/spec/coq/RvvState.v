From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From Qs8Rdsum Require Export Model MemoryModel ArrayWindow Spec.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Definition e1_min240(r:Z):Z := Z.min r 240.
Definition e1_range(M:RDMap)(b s col start count:Z):Z :=
 e1_sum_rows M (b+start*s) s col (Z.to_nat count).
Definition e1_v16(M:RDMap)(b s col start count vl:Z):list Z :=
 vgen vl (fun j=>u16(e1_range M b s (col+j) start count)).
Definition e1_v32(M:RDMap)(b s col count vl:Z):list Z :=
 vgen vl (fun j=>u32(e1_range M b s (col+j) 0 count)).
Definition e1_prefix(M:RDMap)(b rows s k:Z)(Init:list Z):list Z :=
 map (fun j=>Znth (Z.of_nat j) Init 0+e1_sum_rows M b s (Z.of_nat j) (Z.to_nat rows)) (seq 0 (Z.to_nat k)).
Lemma e1_range_zero : forall M b s col start,e1_range M b s col start 0=0.
Proof. reflexivity. Qed.
Lemma e1_range_step : forall M b s col start count,0<=count ->
 e1_range M b s col start (count+1)=e1_range M b s col start count+
 rd_get M (b+(start+count)*s+col).
Proof.
 intros;unfold e1_range.
 replace (count+1) with (Z.succ count) by lia.
 rewrite Z2Nat.inj_succ by lia; simpl.
 rewrite Z2Nat.id by lia;f_equal;f_equal;unfold e1_row_address;ring.
Qed.
Lemma e1_prefix_zero : forall M b rows s Init,e1_prefix M b rows s 0 Init=nil.
Proof. reflexivity. Qed.
Lemma e1_prefix_final : forall M b rows s channels Init,
 e1_prefix M b rows s channels Init=e1_results M b rows channels s Init.
Proof. reflexivity. Qed.
Print Assumptions e1_range_step.
Print Assumptions e1_prefix_final.
