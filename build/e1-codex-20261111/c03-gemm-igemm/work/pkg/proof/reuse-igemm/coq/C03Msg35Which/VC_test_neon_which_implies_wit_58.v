Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03IgemmNew.unit_goal C03IgemmNew.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg29bNeonAddress.AddressEq C03Msg35Support.ExtraTactics C03Gemm.OutputLogic.
Lemma proof_of_test_neon_which_implies_wit_58 : C03IgemmNew.unit_goal.test_neon_which_implies_wit_58.
Proof. unfold C03IgemmNew.unit_goal.test_neon_which_implies_wit_58;lazymatch goal with |-or _ _=>right|_=>idtac end;intros.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *).

repeat multimatch goal with H:(?a+?b)= ?rhs|-_=>progress rewrite H end.
first[
 multimatch goal with |-context[PtrArray.full ?ba ?len ?es]=>
  lazymatch goal with
  | |-PtrArray.full _ _ _ |-- _=>
   multimatch goal with HI:0<= ?i,HJ:?i< len|-_=>
    sep_apply(PtrArray.full_split_to_missing_i ba i len es 0 ltac:(lia));
    unfold StorePtrAsElement.storeA;change ptr_size_Z with 8 in *;
    replace(ba+i*8)with(ba+8*i)by ring;repeat rewrite Z.mul_0_l;repeat rewrite Z.add_0_r;entailer!
   end
  | _=>
   multimatch goal with HI:0<= ?i,HJ:?i< len|-_=>
    prop_apply(PtrArray.missing_i_Zlength ba i 0 len es);Intros_p HL;
    repeat rewrite Z.mul_0_l;repeat rewrite Z.add_0_r;replace(ba+8*i)with(ba+i*8)by ring;
    pose proof(PtrArray.missing_i_merge_to_full ba i len (Znth i es 0) es ltac:(lia))as Close;unfold StorePtrAsElement.storeA in Close;change ptr_size_Z with 8 in Close;sep_apply Close;
    rewrite replace_Znth_Znth by lia;entailer!
   end
  end
 end
|
 multimatch goal with |- context[out_frame ?mr ?c ?cm ?n ?k ?aa ?ww ?lo ?hi ?pp 0 ?off ?width]=>
  pose proof(out_state_open mr c cm n k aa ww lo hi pp 0 off width ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia))as Open;
  replace(c+0*cm+4*off)with(c+4*off)in Open by ring;
  sep_apply Open;repeat multimatch goal with H:(?a+?b)= ?rhs|-_=>progress rewrite H end;unfold progress_at,uniform;entailer!
 end
|
 multimatch goal with |- context[out_frame ?mr ?c ?cm ?n ?k ?aa ?ww ?lo ?hi ?pp 0 ?off ?width] =>
  multimatch goal with |-context[FloatArray.full ?addr width ?yy]=>
   assert(HY:window_good k off width (Znth 0 aa (@nil fp32)) ww yy lo hi)by
    (cbn [Znth];first[eapply store4_window|eapply store2_window|eapply store1_window];eassumption);
   pose proof(out_state_close mr c cm n k aa ww lo hi pp 0 off width yy ltac:(lia)ltac:(lia)ltac:(unfold uniform;lia)ltac:(lia)ltac:(lia) HY)as Close;
   replace(c+0*cm+4*off)with(c+4*off)in Close by ring;
   sep_apply Close;entailer!
  end
 end].
Qed.
