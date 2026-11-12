/* {s8,u8}-vclamp: A = impl/{s8,u8}-vclamp-neon-u64.c (AArch64 NEON), B = impl/{s8,u8}-vclamp-avx2-u128.c (x86-64 AVX2);
 * all four kernels are unmodified in impl/.  One `equivalent` per element type (the two types are independent pairs).
 * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: batch > 0 and batch+15 <= 2^63-1; the input array has batch+15 readable bytes (the kernels are
 *            XNN_OOB_READS: the tail reads one full vector, at most 15 bytes past the end); the two outputs are distinct
 *            writable arrays of `batch` bytes; one params object (min = lo, max = hi) shared by both calls;
 *            lo/hi in the element range of the type.
 *            [VEKTO-C-候选] lo <= hi: for lo > hi the two kernels disagree (XNN-001: the min/max order differs between
 *            the main loop and the tail, and between the two ISAs); the counterexample is proved separately in
 *            proof/bridge (cex_s8 / cex_u8).  XNNPACK's xnn_init_{s8,u8}_minmax_scalar_params asserts
 *            output_min < output_max (src/microparams-init.c:791, :803); lo <= hi is the weaker condition used here.
 *   Ensure : the two outputs are related by outputs_related (spec/observation.v: element-wise equality of the arrays);
 *            the comparator `compare_outputs_s8/u8` (proof/bridge/bridge_*.c) must return 1.
 * The callees' contracts are generated into the bridge units (proof/gen/gen_bridge.py); their bodies are the unmodified
 * kernels (proof/lowered/*, proved in proof/coq/{VclampNeon,VclampAvx}); the intrinsic contracts are in contracts/{neon,avx}.
 */
/*@ Import Coq Require Import VclampSpec.VclampSpec */
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::undef_full : Z -> Z -> Assertion)
               (UCharArray::full : Z -> Z -> list Z -> Assertion)
               (UCharArray::undef_full : Z -> Z -> Assertion)
               (outputs_related : list Z -> list Z -> Prop) */
typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef int int32_t;
typedef unsigned int uint32_t;
typedef unsigned long long size_t;
struct xnn_s8_minmax_params { struct { int32_t min; int32_t max; } scalar; };
struct xnn_u8_minmax_params { struct { uint32_t min; uint32_t max; } scalar; };

int equivalent_s8(size_t batch, const int8_t* input, int8_t* out_neon, int8_t* out_avx2,
                  const struct xnn_s8_minmax_params* params)
/*@ With (L : list Z) (lo : Z) (hi : Z)
    Require 0 < batch && batch + 15 <= 9223372036854775807 && input != 0 && out_neon != 0 && out_avx2 != 0 && params != 0 &&
            -128 <= lo && lo <= hi && hi <= 127 &&
            CharArray::full(input, batch + 15, L) * CharArray::undef_full(out_neon, batch) * CharArray::undef_full(out_avx2, batch) *
            store(&(params->scalar.min), int, lo) * store(&(params->scalar.max), int, hi)
    Ensure exists (X : list Z) (Y : list Z), __return == 1 && outputs_related(X, Y) &&
           CharArray::full(input@pre, batch@pre + 15, L) * CharArray::full(out_neon@pre, batch@pre, X) *
           CharArray::full(out_avx2@pre, batch@pre, Y) *
           store(&(params@pre->scalar.min), int, lo) * store(&(params@pre->scalar.max), int, hi) */
{
  xnn_s8_vclamp_ukernel__neon_u64(batch, input, out_neon, params);
  xnn_s8_vclamp_ukernel__avx2_u128(batch, input, out_avx2, params);
  return compare_outputs_s8(out_neon, out_avx2, batch);
}

int equivalent_u8(size_t batch, const uint8_t* input, uint8_t* out_neon, uint8_t* out_avx2,
                  const struct xnn_u8_minmax_params* params)
/*@ With (L : list Z) (lo : Z) (hi : Z)
    Require 0 < batch && batch + 15 <= 9223372036854775807 && input != 0 && out_neon != 0 && out_avx2 != 0 && params != 0 &&
            0 <= lo && lo <= hi && hi <= 255 &&
            UCharArray::full(input, batch + 15, L) * UCharArray::undef_full(out_neon, batch) * UCharArray::undef_full(out_avx2, batch) *
            store(&(params->scalar.min), unsigned int, lo) * store(&(params->scalar.max), unsigned int, hi)
    Ensure exists (X : list Z) (Y : list Z), __return == 1 && outputs_related(X, Y) &&
           UCharArray::full(input@pre, batch@pre + 15, L) * UCharArray::full(out_neon@pre, batch@pre, X) *
           UCharArray::full(out_avx2@pre, batch@pre, Y) *
           store(&(params@pre->scalar.min), unsigned int, lo) * store(&(params@pre->scalar.max), unsigned int, hi) */
{
  xnn_u8_vclamp_ukernel__neon_u64(batch, input, out_neon, params);
  xnn_u8_vclamp_ukernel__avx2_u128(batch, input, out_avx2, params);
  return compare_outputs_u8(out_neon, out_avx2, batch);
}
