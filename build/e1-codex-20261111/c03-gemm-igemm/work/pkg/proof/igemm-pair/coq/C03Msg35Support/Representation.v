From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From FloatIndirect Require Import InputMapping.
From C03Gemm Require Import PackedHeap PackedFacts RowsHeap.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma mapping_offset_nonnegative K z off es refs blocks:
 0<Zlength refs ->input_mapping K z off es refs blocks ->0<=off.
Proof.
 intros Hlen [_ HM]. specialize(HM 0 ltac:(lia)).
 destruct HM as [[_ [[Hoff _] _]] _];lia.
Qed.
Lemma ptr_array_base_nonnegative x n es:
 0<n ->PtrArray.full x n es |-- “0<=x”.
Proof.
 intros Hn. sep_apply(PtrArray.full_split_to_missing_i x 0 n es 0 ltac:(lia)).
 unfold StorePtrAsElement.storeA. replace(x+0*StorePtrAsElement.sizeA)with x by lia.
 repeat rewrite Z.mul_0_l;repeat rewrite Z.add_0_r.
 prop_apply(valid_store_ptr x (Znth 0 es 0));Intros_p H;unfold isvalidptr in H;entailer!;lia.
Qed.
Lemma float_array_base_nonnegative x n es:
 0<n ->FloatArray.full x n es |-- “0<=x”.
Proof.
 intros Hn. sep_apply(FloatArray.full_split_to_missing_i x 0 n es fp32_zero ltac:(lia)).
 unfold StoreFloatAsElement.storeA. replace(x+0*StoreFloatAsElement.sizeA)with x by lia.
 repeat rewrite Z.mul_0_l;repeat rewrite Z.add_0_r.
 prop_apply(valid_store_float x (Znth 0 es fp32_zero));Intros_p H;unfold isvalidptr_float in H;entailer!;lia.
Qed.
Lemma undef_float_array_base_nonnegative x n:
 0<n ->FloatArray.undef_full x n |-- “0<=x”.
Proof.
 intros Hn. sep_apply(FloatArray.undef_full_split_to_undef_missing_i x 0 n ltac:(lia)).
 unfold StoreFloatAsElement.undefstoreA. replace(x+0*StoreFloatAsElement.sizeA)with x by lia.
 repeat rewrite Z.mul_0_l;repeat rewrite Z.add_0_r.
 prop_apply(valid_undef_store_uint x);Intros_p H;unfold isvalidptr_int in H;entailer!;lia.
Qed.
Lemma packed_base_nonnegative x n k W M:
 0<n ->0<=k ->packed_wf n k W M ->packed_heap x n k W M |-- “0<=x”.
Proof.
 intros Hn Hk HW.
 assert(HG:0<group_count n k).
 { unfold group_count,GemmModel.panel_count.
   pose proof(Z.div_mod(n+7)8 ltac:(lia));pose proof(Z.mod_pos_bound(n+7)8 ltac:(lia)).
   assert(0<(n+7)/8)by lia;nia. }
 pose proof(defined_prefix_bounds n k W M 0 Hn Hk ltac:(lia) HW)as Hmask.
 sep_apply(packed_open x n k W M 0 ltac:(lia));unfold packed_cell.
 replace(x+32*0)with x by lia.
 prop_apply(float_array_base_nonnegative x (Znth 0 M 0) (sublist(8*0)(8*0+Znth 0 M 0)W) ltac:(lia));entailer!.
Qed.
Lemma output_base_nonnegative c cm n:
 0<n ->output_rows 1 c cm n |-- “0<=c”.
Proof.
 intros Hn. sep_apply(output_open 1 c cm n 0 ltac:(lia));unfold output_cell.
 replace(c+0*cm)with c by lia.
 prop_apply(undef_float_array_base_nonnegative c n Hn);entailer!.
Qed.
