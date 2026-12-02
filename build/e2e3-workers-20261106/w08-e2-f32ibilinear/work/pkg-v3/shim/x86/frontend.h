/*@ Import Coq Require Import IbSpec.IbSpec */
/*@ Import Coq Require Import IbSseLib.SseLanes */
/*@ Import Coq Require Import IbSse.Model */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (FloatArray::missing_i : Z -> Z -> Z -> Z -> list fp32 -> Assertion)
               (FloatArray::seg : Z -> Z -> Z -> list fp32 -> Assertion)
               (InFloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (OutFloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (PtrArray::full : Z -> Z -> list Z -> Assertion)
               (PtrArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (PtrArray::seg : Z -> Z -> Z -> list Z -> Assertion)
               (UIntArray::full : Z -> Z -> list Z -> Assertion)
               (UIntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (UIntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
               (UIntArray::undef_full : Z -> Z -> Assertion)
               (UIntArray::undef_seg : Z -> Z -> Z -> Assertion)
               (UIntArray::undef_missing_i : Z -> Z -> Z -> Z -> Assertion)
               (Znth: {A} -> Z -> list A -> A -> A)
               (ib_addr : list Z -> Z -> Z -> Z)
               (ib_run : list Z -> list fp32 -> list fp32 -> list fp32 -> Z -> Z -> Z -> Z -> Z -> list fp32)
               (ib_state : list Z -> list fp32 -> list fp32 -> list fp32 -> Z -> Z -> Z -> Z -> Z -> Z -> list fp32)
               (ib_rows_ok : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
               (ib_geom : Z -> Z -> Z -> Z -> Prop)
               (ib_write : list fp32 -> Z -> list fp32 -> list fp32)
               (fz : fp32)
               (fp32_is : fp32 -> fp32 -> Prop)
               (two64 : Z) (two62 : Z) (wrap64 : Z -> Z)
               (sse_lane : fp32 -> Z)
               (sse_loadu_lanes : list fp32 -> Z -> list Z)
               (sse_loadl_lanes : list Z -> list fp32 -> list Z)
               (sse_add_lanes : list Z -> list Z -> list Z)
               (sse_sub_lanes : list Z -> list Z -> list Z)
               (sse_mul_lanes : list Z -> list Z -> list Z)
               (sse_unpacklo_lanes : list Z -> list Z -> list Z)
               (sse_movelh_lanes : list Z -> list Z -> list Z)
               (sse_movehl_lanes : list Z -> list Z -> list Z)
               (sse_storeu_vals : list Z -> list fp32)
               (sse_storel_vals : list Z -> list fp32)
               (sse_store_ss_vals : list Z -> list fp32)
               (sse_splat : Z -> list Z) */
typedef unsigned long long size_t;
typedef unsigned long long uintptr_t;
typedef struct __m128 { unsigned int s[4]; } __m128;
typedef struct __m64 { unsigned int s[2]; } __m64;
#define NULL 0
#define XNN_UNLIKELY(x) (x)
#define XNN_OOB_READS
#define assert(c) qcp_assert(c)
/*@ include strategies "float_array.strategies" */
/*@ include strategies "ptr_array.strategies" */
/*@ include strategies "uint_full_undef.strategies" */
