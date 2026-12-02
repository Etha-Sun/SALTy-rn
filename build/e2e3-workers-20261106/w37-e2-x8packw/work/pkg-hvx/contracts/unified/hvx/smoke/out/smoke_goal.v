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
Require Import HvxLib.HvxModel.
Require Import HvxLib.HvxMem.
Require Import HvxLib.HvxStructModel.
Local Open Scope sac.

(*----- Function smoke -----*)

Definition smoke_return_wit_1 := 
forall (rt_pre: Z) (a_pre: Z) (r_pre: Z) (U: (@list Z)) ,
  (UCharArray.full &((a_pre)  # "HVX_Vector" ->ₛ "s") 128 U )
  **  (UCharArray.full &((r_pre)  # "HVX_Vector" ->ₛ "s") 128 (hvx_vror (U) (rt_pre)) )
|--
  (UCharArray.full &((a_pre)  # "HVX_Vector" ->ₛ "s") 128 U )
  **  (UCharArray.full &((r_pre)  # "HVX_Vector" ->ₛ "s") 128 (hvx_vror (U) (rt_pre)) )
.

Definition smoke_partial_solve_wit_1 := 
forall (a_pre: Z) (r_pre: Z) (U: (@list Z)) ,
  (UCharArray.undef_full &((r_pre)  # "HVX_Vector" ->ₛ "s") 128 )
  **  (UCharArray.full &((a_pre)  # "HVX_Vector" ->ₛ "s") 128 U )
|--
  (UCharArray.undef_full &((r_pre)  # "HVX_Vector" ->ₛ "s") 128 )
  **  (UCharArray.full &((a_pre)  # "HVX_Vector" ->ₛ "s") 128 U )
.

(*----- Function smoke_load -----*)

Definition smoke_load_return_wit_1 := 
forall (n_pre: Z) (p_pre: Z) (r_pre: Z) (L: (@list Z)) (PreH1 : (128 <= n_pre)) ,
  (UCharArray.full p_pre n_pre L )
  **  (UCharArray.full &((r_pre)  # "HVX_Vector" ->ₛ "s") 128 (hvx_load_u8 (L) (0)) )
|--
  (UCharArray.full p_pre n_pre L )
  **  (UCharArray.full &((r_pre)  # "HVX_Vector" ->ₛ "s") 128 (hvx_load_u8 (L) (0)) )
.

Definition smoke_load_partial_solve_wit_1_pure := 
forall (n_pre: Z) (p_pre: Z) (r_pre: Z) (L: (@list Z)) (PreH1 : (128 <= n_pre)) ,
  ((( &( "r" ) )) # Ptr  |-> r_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  (UCharArray.full p_pre n_pre L )
  **  (UCharArray.undef_full &((r_pre)  # "HVX_Vector" ->ₛ "s") 128 )
|--
  “ (0 <= 0) ” 
  &&  “ ((0 + 128 ) <= n_pre) ” 
  &&  “ (p_pre = (p_pre + (0 * sizeof(UCHAR) ) )) ”
.

Definition smoke_load_partial_solve_wit_1_aux := 
forall (n_pre: Z) (p_pre: Z) (r_pre: Z) (L: (@list Z)) (PreH1 : (128 <= n_pre)) ,
  (UCharArray.full p_pre n_pre L )
  **  (UCharArray.undef_full &((r_pre)  # "HVX_Vector" ->ₛ "s") 128 )
|--
  “ (0 <= 0) ” 
  &&  “ ((0 + 128 ) <= n_pre) ” 
  &&  “ (p_pre = (p_pre + (0 * sizeof(UCHAR) ) )) ” 
  &&  “ (128 <= n_pre) ”
  &&  (UCharArray.full p_pre n_pre L )
  **  (UCharArray.undef_full &((r_pre)  # "HVX_Vector" ->ₛ "s") 128 )
.

Definition smoke_load_partial_solve_wit_1 := smoke_load_partial_solve_wit_1_pure -> smoke_load_partial_solve_wit_1_aux.

(*----- Function smoke_store -----*)

Definition smoke_store_return_wit_1 := 
forall (m_pre: Z) (v_pre: Z) (p_pre: Z) (V: (@list Z)) (PreH1 : (128 <= m_pre)) ,
  (UCharArray.full p_pre 128 (hvx_store_u8 (V)) )
  **  (UCharArray.undef_full (p_pre + (128 * sizeof(UCHAR))) (m_pre - 128 ) )
  **  (UCharArray.full &((v_pre)  # "HVX_Vector" ->ₛ "s") 128 V )
|--
  (UCharArray.full p_pre 128 (hvx_store_u8 (V)) )
  **  (UCharArray.undef_full (p_pre + (128 * sizeof(UCHAR))) (m_pre - 128 ) )
  **  (UCharArray.full &((v_pre)  # "HVX_Vector" ->ₛ "s") 128 V )
.

Definition smoke_store_partial_solve_wit_1_pure := 
forall (m_pre: Z) (v_pre: Z) (p_pre: Z) (V: (@list Z)) (PreH1 : (128 <= m_pre)) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "v" ) )) # Ptr  |-> v_pre)
  **  ((( &( "m" ) )) # UInt64  |-> m_pre)
  **  (UCharArray.undef_full p_pre m_pre )
  **  (UCharArray.full &((v_pre)  # "HVX_Vector" ->ₛ "s") 128 V )
|--
  “ (128 <= m_pre) ”
.

Definition smoke_store_partial_solve_wit_1_aux := 
forall (m_pre: Z) (v_pre: Z) (p_pre: Z) (V: (@list Z)) (PreH1 : (128 <= m_pre)) ,
  (UCharArray.undef_full p_pre m_pre )
  **  (UCharArray.full &((v_pre)  # "HVX_Vector" ->ₛ "s") 128 V )
|--
  “ (128 <= m_pre) ” 
  &&  “ (128 <= m_pre) ”
  &&  (UCharArray.undef_full p_pre m_pre )
  **  (UCharArray.full &((v_pre)  # "HVX_Vector" ->ₛ "s") 128 V )
.

Definition smoke_store_partial_solve_wit_1 := smoke_store_partial_solve_wit_1_pure -> smoke_store_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_smoke_return_wit_1 : smoke_return_wit_1.
Axiom proof_of_smoke_partial_solve_wit_1 : smoke_partial_solve_wit_1.
Axiom proof_of_smoke_load_return_wit_1 : smoke_load_return_wit_1.
Axiom proof_of_smoke_load_partial_solve_wit_1_pure : smoke_load_partial_solve_wit_1_pure.
Axiom proof_of_smoke_load_partial_solve_wit_1 : smoke_load_partial_solve_wit_1.
Axiom proof_of_smoke_store_return_wit_1 : smoke_store_return_wit_1.
Axiom proof_of_smoke_store_partial_solve_wit_1_pure : smoke_store_partial_solve_wit_1_pure.
Axiom proof_of_smoke_store_partial_solve_wit_1 : smoke_store_partial_solve_wit_1.

End VC_Correct.
