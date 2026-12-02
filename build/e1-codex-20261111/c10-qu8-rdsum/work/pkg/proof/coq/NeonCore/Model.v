From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From Qu8Rdsum Require Export BoptModel.
Import ListNotations.
Local Open Scope Z_scope.
Definition rd_u64(x:Z):Z := unsigned_last_nbits x 64.
Definition rd_partial(M:RDMap)(base rows channels stride k:Z)(Init:list Z):list Z :=
 firstn(Z.to_nat k)(rd_results M base rows channels stride Init)++skipn(Z.to_nat k)Init.
Definition rd_acc32(M:RDMap)(base stride col rows i vl:Z):Z :=
 if Z.ltb i vl then rs_u32(rd_column M base rows stride(col+i))else 0.
Definition rd_acc16(M:RDMap)(base stride col start count i vl:Z):Z :=
 if Z.ltb i vl then rs_u16(rd_column M(base+start*stride)count stride(col+i))else 0.
Definition rd_done(r cb:Z):Z := Z.min(rd_min252 r)(rd_min252 r-cb).
Definition rd_mod252(x:Z):Z := x mod 252.
Definition rd_ptr_gate(live p expected:Z):Prop := live<=0 \/ p=expected.
Definition rd_progress(rows r:Z):Prop := r=0 \/ rd_mod252(rows-r)=0.
Definition rd_bit4(n:Z):Z := Z.land n 4.
Definition rd_bit2(n:Z):Z := Z.land n 2.

Definition rd_inner_gate(r cb p expected:Z):Prop := (r<=252 /\ cb<=0) \/ p=expected.
Definition rd_select_ptr(live lane normal zero:Z):Z := if Z.ltb lane live then normal else zero.
Definition rd_tail_lane(i channels:Z):Z := (i+rd_bit2 channels) mod 4.
Definition rd_result_lane(M:RDMap)(base rows stride col:Z)(Init:list Z):Z :=
 rs_u32(Znth col Init 0+rd_column M base rows stride col).
Definition rd_init_range(A:list Z):Prop :=forall i,0<=i<Zlength A ->0<=Znth i A 0<=4294967295.
Definition n_list4 (a b c d:Z):list Z := a::b::c::d::nil.
Definition n_list8 (a b c d e f g h:Z):list Z := a::b::c::d::e::f::g::h::nil.
Definition n_some (A:list Z):list(option Z) := map (@Some Z) A.

From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.
Lemma n_uint_split3 : forall p n k vl A,
 0<=k -> 0<=vl -> k+vl<=n ->
 UIntArray.full p n A |--
 UIntArray.full p k (sublist 0 k A) **
 UIntArray.full (p+k*sizeof(UINT)) vl (sublist k (k+vl) A) **
 UIntArray.full (p+(k+vl)*sizeof(UINT)) (n-k-vl) (sublist (k+vl) n A).
Proof.
 intros p n k vl A Hk Hv Hn.
 sep_apply (UIntArray.full_split_to_full p k n A ltac:(lia)).
 sep_apply (UIntArray.full_split_to_full (p+k*StoreUIntAsElement.sizeA) vl (n-k) (sublist k n A) ltac:(lia)).
 rewrite (Zsublist_Zsublist vl n 0 k A) by lia.
 rewrite (Zsublist_Zsublist (n-k) n vl k A) by lia.
 unfold StoreUIntAsElement.sizeA.
 replace (0+k) with k by lia.
 replace (vl+k) with (k+vl) by lia.
 replace (n-k+k) with n by lia.
 replace (p+k*sizeof(UINT)+vl*sizeof(UINT)) with (p+(k+vl)*sizeof(UINT)) by ring.
 entailer!.
Qed.
Print Assumptions n_uint_split3.

Definition n_tail_bits(c:Z):Prop :=
 rd_bit2 c=Z.land c 2 /\
 rd_bit4 c=Z.land c 4 /\
 rd_bit2 c=2*Z.rem(Z.quot c 2)2 /\
 0<=Z.rem(Z.quot c 2)2<=1 /\
 rd_bit4 c=4*Z.rem(Z.quot c 4)2 /\
 0<=Z.rem(Z.quot c 4)2<=1 /\
 rd_bit2 c=2*Z.rem(Z.div c 2)2 /\
 0<=Z.rem(Z.div c 2)2<=1 /\
 rd_bit4 c=4*Z.rem(Z.div c 4)2 /\
 0<=Z.rem(Z.div c 4)2<=1 /\
 0<=rd_bit2 c /\
 rd_bit2 c<=c /\
 0<=rd_bit4 c /\
 rd_bit4 c<=c /\
 0<=Z.land c 1 /\
 Z.land c 1<=1 /\
 Z.rem c 8=rd_bit4 c+rd_bit2 c+Z.land c 1.
Lemma n_tail_bits_valid : forall c,0<=c<32 ->n_tail_bits c.
Proof.
 intros c HC.
 assert(Hcases:c=0 \/ c=1 \/ c=2 \/ c=3 \/ c=4 \/ c=5 \/ c=6 \/ c=7 \/ c=8 \/ c=9 \/ c=10 \/ c=11 \/ c=12 \/ c=13 \/ c=14 \/ c=15 \/ c=16 \/ c=17 \/ c=18 \/ c=19 \/ c=20 \/ c=21 \/ c=22 \/ c=23 \/ c=24 \/ c=25 \/ c=26 \/ c=27 \/ c=28 \/ c=29 \/ c=30 \/ c=31) by lia.
 destruct Hcases as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 all:subst c;vm_compute;intuition congruence.
Qed.
Print Assumptions n_tail_bits_valid.

Lemma n_bit2_nonzero : forall c,0<=c<8 ->Z.land c 2<>0 ->rd_bit2 c=2 /\ 2<=c.
Proof.
 intros c HC HNZ.
 assert(Hcases:c=0 \/ c=1 \/ c=2 \/ c=3 \/ c=4 \/ c=5 \/ c=6 \/ c=7) by lia.
 destruct Hcases as [H|[H|[H|[H|[H|[H|[H|H]]]]]]].
 all:subst c;vm_compute in *;intuition congruence.
Qed.
Print Assumptions n_bit2_nonzero.

Lemma n_bit4_nonzero : forall c,0<=c<8 ->Z.land c 4<>0 ->rd_bit4 c=4 /\ 4<=c.
Proof.
 intros c HC HNZ.
 assert(Hcases:c=0 \/ c=1 \/ c=2 \/ c=3 \/ c=4 \/ c=5 \/ c=6 \/ c=7) by lia.
 destruct Hcases as [H|[H|[H|[H|[H|[H|[H|H]]]]]]].
 all:subst c;vm_compute in *;intuition congruence.
Qed.
Print Assumptions n_bit4_nonzero.
