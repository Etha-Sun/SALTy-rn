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
From MpX86u8 Require Import kernel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import X86Lib.X86Base.
Require Import X86Lib.X86Lib.
Require Import CommonLib.CommonLib.
Require Import CommonLib.FloorModel.
Require Import CommonLib.CommonLibV171.
Require Import Mp.MpModel Mp.MpModel2.
Require Import Mp.MpX86.
Local Open Scope sac.

From Mp Require Import MpX86Tac MpX86Cell MpX86Rel MpX86St MpX86StU MpX86Byte MpX86Ctx MpX86K MpLemmas MpLemmas2 MpTac MpTac2 MpTac3 MpArr MpPtr MpX86End MpX86EndU MpPix.

Lemma proof_of_xnn_max_u8_return_wit_1 : xnn_max_u8_return_wit_1.
Proof. unfold xnn_max_u8_return_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_max_u8_partial_solve_wit_1 : xnn_max_u8_partial_solve_wit_1.
Proof. unfold xnn_max_u8_partial_solve_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_min_u8_return_wit_1 : xnn_min_u8_return_wit_1.
Proof. unfold xnn_min_u8_return_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_min_u8_partial_solve_wit_1 : xnn_min_u8_partial_solve_wit_1.
Proof. unfold xnn_min_u8_partial_solve_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_loadu_u8_partial_solve_wit_1_pure : xnn_loadu_u8_partial_solve_wit_1_pure.
Proof. unfold xnn_loadu_u8_partial_solve_wit_1_pure. x86_gen.
Qed.

Lemma proof_of_xnn_loadu_u8_partial_solve_wit_1 : xnn_loadu_u8_partial_solve_wit_1.
Proof. unfold xnn_loadu_u8_partial_solve_wit_1, xnn_loadu_u8_partial_solve_wit_1_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_storeu_u8_partial_solve_wit_1_pure : xnn_storeu_u8_partial_solve_wit_1_pure.
Proof. unfold xnn_storeu_u8_partial_solve_wit_1_pure. x86_gen.
Qed.

Lemma proof_of_xnn_storeu_u8_partial_solve_wit_1 : xnn_storeu_u8_partial_solve_wit_1.
Proof. unfold xnn_storeu_u8_partial_solve_wit_1, xnn_storeu_u8_partial_solve_wit_1_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_set1_u8_partial_solve_wit_1 : xnn_set1_u8_partial_solve_wit_1.
Proof. unfold xnn_set1_u8_partial_solve_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_safety_wit_1 : xnn_load_tail_u8_safety_wit_1.
Proof. unfold xnn_load_tail_u8_safety_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_safety_wit_2 : xnn_load_tail_u8_safety_wit_2.
Proof. unfold xnn_load_tail_u8_safety_wit_2. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_safety_wit_3 : xnn_load_tail_u8_safety_wit_3.
Proof. unfold xnn_load_tail_u8_safety_wit_3. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_safety_wit_4 : xnn_load_tail_u8_safety_wit_4.
Proof. unfold xnn_load_tail_u8_safety_wit_4. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_partial_solve_wit_1_pure : xnn_load_tail_u8_partial_solve_wit_1_pure.
Proof. unfold xnn_load_tail_u8_partial_solve_wit_1_pure. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_partial_solve_wit_1 : xnn_load_tail_u8_partial_solve_wit_1.
Proof. unfold xnn_load_tail_u8_partial_solve_wit_1, xnn_load_tail_u8_partial_solve_wit_1_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_partial_solve_wit_2_pure : xnn_load_tail_u8_partial_solve_wit_2_pure.
Proof. unfold xnn_load_tail_u8_partial_solve_wit_2_pure. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_partial_solve_wit_2 : xnn_load_tail_u8_partial_solve_wit_2.
Proof. unfold xnn_load_tail_u8_partial_solve_wit_2, xnn_load_tail_u8_partial_solve_wit_2_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_partial_solve_wit_3_pure : xnn_load_tail_u8_partial_solve_wit_3_pure.
Proof. unfold xnn_load_tail_u8_partial_solve_wit_3_pure. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_u8_partial_solve_wit_3 : xnn_load_tail_u8_partial_solve_wit_3.
Proof. unfold xnn_load_tail_u8_partial_solve_wit_3, xnn_load_tail_u8_partial_solve_wit_3_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_1 : xnn_load_tail_safe_u8_safety_wit_1.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_2 : xnn_load_tail_safe_u8_safety_wit_2.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_2. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_3 : xnn_load_tail_safe_u8_safety_wit_3.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_3. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_4 : xnn_load_tail_safe_u8_safety_wit_4.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_4. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_5 : xnn_load_tail_safe_u8_safety_wit_5.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_5. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_6 : xnn_load_tail_safe_u8_safety_wit_6.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_6. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_7 : xnn_load_tail_safe_u8_safety_wit_7.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_7. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_8 : xnn_load_tail_safe_u8_safety_wit_8.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_8. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_9 : xnn_load_tail_safe_u8_safety_wit_9.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_9. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_10 : xnn_load_tail_safe_u8_safety_wit_10.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_10. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_11 : xnn_load_tail_safe_u8_safety_wit_11.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_11. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_12 : xnn_load_tail_safe_u8_safety_wit_12.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_12. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_13 : xnn_load_tail_safe_u8_safety_wit_13.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_13. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_14 : xnn_load_tail_safe_u8_safety_wit_14.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_14. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_15 : xnn_load_tail_safe_u8_safety_wit_15.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_15. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_16 : xnn_load_tail_safe_u8_safety_wit_16.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_16. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_17 : xnn_load_tail_safe_u8_safety_wit_17.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_17. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_18 : xnn_load_tail_safe_u8_safety_wit_18.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_18. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_19 : xnn_load_tail_safe_u8_safety_wit_19.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_19. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_20 : xnn_load_tail_safe_u8_safety_wit_20.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_20. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_21 : xnn_load_tail_safe_u8_safety_wit_21.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_21. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_22 : xnn_load_tail_safe_u8_safety_wit_22.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_22. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_23 : xnn_load_tail_safe_u8_safety_wit_23.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_23. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_24 : xnn_load_tail_safe_u8_safety_wit_24.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_24. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_25 : xnn_load_tail_safe_u8_safety_wit_25.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_25. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_26 : xnn_load_tail_safe_u8_safety_wit_26.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_26. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_27 : xnn_load_tail_safe_u8_safety_wit_27.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_27. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_28 : xnn_load_tail_safe_u8_safety_wit_28.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_28. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_29 : xnn_load_tail_safe_u8_safety_wit_29.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_29. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_30 : xnn_load_tail_safe_u8_safety_wit_30.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_30. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_31 : xnn_load_tail_safe_u8_safety_wit_31.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_31. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_32 : xnn_load_tail_safe_u8_safety_wit_32.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_32. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_33 : xnn_load_tail_safe_u8_safety_wit_33.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_33. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_34 : xnn_load_tail_safe_u8_safety_wit_34.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_34. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_35 : xnn_load_tail_safe_u8_safety_wit_35.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_35. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_36 : xnn_load_tail_safe_u8_safety_wit_36.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_36. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_37 : xnn_load_tail_safe_u8_safety_wit_37.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_37. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_38 : xnn_load_tail_safe_u8_safety_wit_38.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_38. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_39 : xnn_load_tail_safe_u8_safety_wit_39.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_39. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_40 : xnn_load_tail_safe_u8_safety_wit_40.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_40. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_41 : xnn_load_tail_safe_u8_safety_wit_41.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_41. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_42 : xnn_load_tail_safe_u8_safety_wit_42.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_42. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_43 : xnn_load_tail_safe_u8_safety_wit_43.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_43. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_44 : xnn_load_tail_safe_u8_safety_wit_44.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_44. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_45 : xnn_load_tail_safe_u8_safety_wit_45.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_45. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_46 : xnn_load_tail_safe_u8_safety_wit_46.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_46. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_47 : xnn_load_tail_safe_u8_safety_wit_47.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_47. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_48 : xnn_load_tail_safe_u8_safety_wit_48.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_48. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_49 : xnn_load_tail_safe_u8_safety_wit_49.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_49. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_50 : xnn_load_tail_safe_u8_safety_wit_50.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_50. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_51 : xnn_load_tail_safe_u8_safety_wit_51.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_51. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_52 : xnn_load_tail_safe_u8_safety_wit_52.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_52. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_53 : xnn_load_tail_safe_u8_safety_wit_53.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_53. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_safety_wit_54 : xnn_load_tail_safe_u8_safety_wit_54.
Proof. unfold xnn_load_tail_safe_u8_safety_wit_54. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_return_wit_1 : xnn_load_tail_safe_u8_return_wit_1.
Proof. unfold xnn_load_tail_safe_u8_return_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_partial_solve_wit_1_pure : xnn_load_tail_safe_u8_partial_solve_wit_1_pure.
Proof. unfold xnn_load_tail_safe_u8_partial_solve_wit_1_pure. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_partial_solve_wit_1 : xnn_load_tail_safe_u8_partial_solve_wit_1.
Proof. unfold xnn_load_tail_safe_u8_partial_solve_wit_1, xnn_load_tail_safe_u8_partial_solve_wit_1_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_partial_solve_wit_2_pure : xnn_load_tail_safe_u8_partial_solve_wit_2_pure.
Proof. unfold xnn_load_tail_safe_u8_partial_solve_wit_2_pure. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_partial_solve_wit_2 : xnn_load_tail_safe_u8_partial_solve_wit_2.
Proof. unfold xnn_load_tail_safe_u8_partial_solve_wit_2, xnn_load_tail_safe_u8_partial_solve_wit_2_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_partial_solve_wit_3 : xnn_load_tail_safe_u8_partial_solve_wit_3.
Proof. unfold xnn_load_tail_safe_u8_partial_solve_wit_3. x86_gen.
Qed.

Lemma proof_of_xnn_load_tail_safe_u8_partial_solve_wit_4 : xnn_load_tail_safe_u8_partial_solve_wit_4.
Proof. unfold xnn_load_tail_safe_u8_partial_solve_wit_4, xnn_load_tail_safe_u8_partial_solve_wit_4_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_1 : xnn_store_tail_u8_safety_wit_1.
Proof. unfold xnn_store_tail_u8_safety_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_2 : xnn_store_tail_u8_safety_wit_2.
Proof. unfold xnn_store_tail_u8_safety_wit_2. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_3 : xnn_store_tail_u8_safety_wit_3.
Proof. unfold xnn_store_tail_u8_safety_wit_3. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_4 : xnn_store_tail_u8_safety_wit_4.
Proof. unfold xnn_store_tail_u8_safety_wit_4. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_5 : xnn_store_tail_u8_safety_wit_5.
Proof. unfold xnn_store_tail_u8_safety_wit_5. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_6 : xnn_store_tail_u8_safety_wit_6.
Proof. unfold xnn_store_tail_u8_safety_wit_6. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_7 : xnn_store_tail_u8_safety_wit_7.
Proof. unfold xnn_store_tail_u8_safety_wit_7. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_8 : xnn_store_tail_u8_safety_wit_8.
Proof. unfold xnn_store_tail_u8_safety_wit_8. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_9 : xnn_store_tail_u8_safety_wit_9.
Proof. unfold xnn_store_tail_u8_safety_wit_9. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_10 : xnn_store_tail_u8_safety_wit_10.
Proof. unfold xnn_store_tail_u8_safety_wit_10. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_11 : xnn_store_tail_u8_safety_wit_11.
Proof. unfold xnn_store_tail_u8_safety_wit_11. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_12 : xnn_store_tail_u8_safety_wit_12.
Proof. unfold xnn_store_tail_u8_safety_wit_12. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_13 : xnn_store_tail_u8_safety_wit_13.
Proof. unfold xnn_store_tail_u8_safety_wit_13. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_safety_wit_14 : xnn_store_tail_u8_safety_wit_14.
Proof. unfold xnn_store_tail_u8_safety_wit_14. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_return_wit_1 : xnn_store_tail_u8_return_wit_1.
Proof. unfold xnn_store_tail_u8_return_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_1 : xnn_store_tail_u8_partial_solve_wit_1.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_1. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_2_pure : xnn_store_tail_u8_partial_solve_wit_2_pure.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_2_pure. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_2 : xnn_store_tail_u8_partial_solve_wit_2.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_2, xnn_store_tail_u8_partial_solve_wit_2_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_3_pure : xnn_store_tail_u8_partial_solve_wit_3_pure.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_3_pure. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_3 : xnn_store_tail_u8_partial_solve_wit_3.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_3, xnn_store_tail_u8_partial_solve_wit_3_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_4 : xnn_store_tail_u8_partial_solve_wit_4.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_4, xnn_store_tail_u8_partial_solve_wit_4_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_5 : xnn_store_tail_u8_partial_solve_wit_5.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_5. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_6 : xnn_store_tail_u8_partial_solve_wit_6.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_6. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_7 : xnn_store_tail_u8_partial_solve_wit_7.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_7. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_8 : xnn_store_tail_u8_partial_solve_wit_8.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_8. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_9 : xnn_store_tail_u8_partial_solve_wit_9.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_9, xnn_store_tail_u8_partial_solve_wit_9_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_10_pure : xnn_store_tail_u8_partial_solve_wit_10_pure.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_10_pure. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_10 : xnn_store_tail_u8_partial_solve_wit_10.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_10, xnn_store_tail_u8_partial_solve_wit_10_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_11 : xnn_store_tail_u8_partial_solve_wit_11.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_11. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_12_pure : xnn_store_tail_u8_partial_solve_wit_12_pure.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_12_pure. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_12 : xnn_store_tail_u8_partial_solve_wit_12.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_12, xnn_store_tail_u8_partial_solve_wit_12_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_13 : xnn_store_tail_u8_partial_solve_wit_13.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_13, xnn_store_tail_u8_partial_solve_wit_13_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_14_pure : xnn_store_tail_u8_partial_solve_wit_14_pure.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_14_pure. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_14 : xnn_store_tail_u8_partial_solve_wit_14.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_14, xnn_store_tail_u8_partial_solve_wit_14_aux. intros _. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_15 : xnn_store_tail_u8_partial_solve_wit_15.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_15. x86_gen.
Qed.

Lemma proof_of_xnn_store_tail_u8_partial_solve_wit_16 : xnn_store_tail_u8_partial_solve_wit_16.
Proof. unfold xnn_store_tail_u8_partial_solve_wit_16. x86_gen.
Qed.

