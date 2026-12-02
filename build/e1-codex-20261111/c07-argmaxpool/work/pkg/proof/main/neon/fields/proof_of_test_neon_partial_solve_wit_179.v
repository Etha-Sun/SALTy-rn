From Coq Require Import ZArith Bool List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonVCSupport NeonStructs NeonScanTactic NeonTail NeonDataFrame.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- _ \/ _=>left;vc_intros| |-forall _,_=>intro;vc_intros| _=>idtac end.
Local Opaque pool_valid row_match a_regs a_output a_index.
Lemma checked : test_neon_partial_solve_wit_179.
Proof. unfold test_neon_partial_solve_wit_179;intro Hpure;unfold test_neon_partial_solve_wit_179_aux;vc_intros;
 try unfold UndefStructPredfloat32x4_t;try unfold UndefStructPredfloat32x2_t;try unfold UndefStructPreduint32x4_t;try unfold UndefStructPreduint32x2_t;
 try change(sizeof(PTR))with 8;try change(sizeof(FLOAT))with 4;try change(sizeof(UINT))with 4;
 try(pose proof(a_tail2_bounds c ltac:(lia))as Htail);
 subst pooling_elements channels;rewrite ?a_rep_add_one,?Z.sub_diag;try change(sizeof(UCHAR))with 1;
 rewrite ?UIntArray.undef_full_empty,?FloatArray.undef_full_empty,?UCharArray.undef_full_empty.
 all:try exact(0:Z).
 opaque_neon_data;subst input_pixel_stride input_increment output_increment index_increment input_offset;normalize_cell_values;repeat forget_destination;align_neon_arrays;opaque_arrays;rewrite ?logic_equiv_sepcon_emp,?sepcon_emp_logic_equiv';close_pure_and_frame_math. Qed.
