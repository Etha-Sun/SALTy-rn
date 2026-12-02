From Coq Require Import ZArith Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From C03Gemm Require Import PackedHeap.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
(* Which-implies contracts quantify over mathematical integers independently of
   the enclosing C path. Keep this bridge valid even for negative ghost inputs. *)
Lemma positive_product_quot_div : forall x factor g,
 0<=g ->g<Z.quot x 8*factor ->g<(x/8)*factor.
Proof.
 intros x factor g Hg HG. destruct(Z_le_gt_dec 0 x) as [HX|HX].
 - rewrite Z.quot_div_nonneg in HG by lia. exact HG.
 - pose proof(Z.quot_rem x 8 ltac:(lia)) as EQ.
   pose proof(Z.rem_bound_abs x 8 ltac:(lia)) as HR.
   change (Z.abs(Z.rem x 8)<8) in HR. apply Z.abs_lt in HR.
   pose proof(Z.div_mod x 8 ltac:(lia)) as ED.
   pose proof(Z.mod_pos_bound x 8 ltac:(lia)) as HM.
   assert(HQ:Z.quot x 8<=0) by lia.
   assert(HD:x/8<=Z.quot x 8) by lia.
   assert(HF:factor<0) by nia.
   assert(HP:0<=(Z.quot x 8-x/8)*(-factor))
    by (apply Z.mul_nonneg_nonneg;lia).
   nia.
Qed.
Lemma group_index_C : forall n k g,
 0<=g<Z.quot(n+7)8*(k+1) ->0<=g<group_count n k.
Proof.
 intros n k g [HL HU]. split;[assumption|].
 unfold group_count,GemmModel.panel_count.
 apply (positive_product_quot_div (n+7) (k+1) g);assumption.
Qed.
Theorem packed_open_readable_C : forall w n k W M g,
 0<=g<Z.quot(n+7)8*(k+1) ->packed_wf n k W M ->
 packed_heap w n k W M |--
 “ 0<=Znth g M 0<=8 ” && (packed_cell w W M g ** packed_except w n k W M g).
Proof.
 intros w n k W M g HG WF.
 pose proof(group_index_C n k g HG) as HM.
 destruct WF as [_ [_ HB]]. specialize(HB g HM).
 eapply derivable1_trans;[apply packed_open;exact HM|].
 unfold packed_cell.
 prop_apply(FloatArray.full_Zlength (w+32*g) (Znth g M 0)
  (sublist (8*g) (8*g+Znth g M 0) W));Intros.
 pose proof(Zlength_nonneg (sublist (8*g) (8*g+Znth g M 0) W)).
 entailer!;lia.
Qed.
Theorem packed_close_C : forall w n k W M g,
 0<=g<Z.quot(n+7)8*(k+1) ->
 packed_cell w W M g ** packed_except w n k W M g |--packed_heap w n k W M.
Proof. intros;apply packed_close;now apply group_index_C. Qed.
Set Printing All.
Print Assumptions positive_product_quot_div.
Print Assumptions group_index_C.
Print Assumptions packed_open_readable_C.
Print Assumptions packed_close_C.
