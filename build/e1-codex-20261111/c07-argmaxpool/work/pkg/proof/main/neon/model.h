/*@ Import Coq Require Import ArgmaxPool.PoolEnv ArgmaxPool.NeonStructs ArgmaxPool.NeonPoolEnv */
/*@ Extern Coq (PoolEnv :: *) */
/*@ Extern Coq 
 (env_pixels : PoolEnv -> Z)  (env_rows : PoolEnv -> Z)  (env_channels : PoolEnv -> Z)  (env_input : PoolEnv -> Z)  (env_offset : PoolEnv -> Z)  (env_stride : PoolEnv -> Z)  (env_output : PoolEnv -> Z)  (env_index : PoolEnv -> Z)  (env_input_inc : PoolEnv -> Z)  (env_output_inc : PoolEnv -> Z)  (env_index_inc : PoolEnv -> Z)  (env_fbase : PoolEnv -> Z)  (env_pbase : PoolEnv -> Z)  (env_obase : PoolEnv -> Z)  (env_ibase : PoolEnv -> Z)
 (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion) (UIntArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
 (some_all : {A} -> list A -> list (option A)) (some_pre : {A} -> list A -> Z -> list (option A))
 (env_F : PoolEnv -> list (option fp32)) (env_P : PoolEnv -> list Z)
 (env_O : PoolEnv -> list (option fp32)) (env_I : PoolEnv -> list (option Z))
 (pool_valid : PoolEnv -> Prop) (table_at : PoolEnv -> Z -> Z) (offset_at : PoolEnv -> Z -> Z)
 (output_at : PoolEnv -> Z -> Z) (index_at : PoolEnv -> Z -> Z) (table_ix : PoolEnv -> Z -> Z)
 (row_ptr : PoolEnv -> Z -> Z -> Z) (row_at : PoolEnv -> Z -> Z -> Z) (row_ix : PoolEnv -> Z -> Z -> Z)
 (completed_output : PoolEnv -> Z -> list (option fp32)) (completed_index : PoolEnv -> Z -> list (option Z))
 (prefix_output : PoolEnv -> Z -> Z -> list (option fp32)) (prefix_index : PoolEnv -> Z -> Z -> list (option Z))
 (row_window : PoolEnv -> Z -> Z -> Z -> Z -> list fp32)
 (uint_window_frame : Z -> Z -> list (option Z) -> Z -> Z -> Assertion)
 (float_window_frame : Z -> Z -> list (option fp32) -> Z -> Z -> Assertion)
 (output_ix : PoolEnv -> Z -> Z) (index_ix : PoolEnv -> Z -> Z)
 (written_output : PoolEnv -> Z -> Z -> Z -> list Z -> list (option fp32)) (written_index : PoolEnv -> Z -> Z -> Z -> list Z -> list (option Z))
 (regs_match : PoolEnv -> Z -> Z -> Z -> Z -> list Z -> list Z -> Prop)
 (row_match : PoolEnv -> Z -> Z -> Z -> Z -> list Z -> Prop)
 (pool_u32 : Z -> Z) (u64 : Z -> Z) */
/*@ include strategies "array_forget.strategies" */
/*@ include strategies "ptr_array.strategies" */
/*@ include strategies "neon_array.strategies" */
typedef unsigned long long uintptr_t;
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(c) qcp_assert(c)
#define XNN_OOB_READS
