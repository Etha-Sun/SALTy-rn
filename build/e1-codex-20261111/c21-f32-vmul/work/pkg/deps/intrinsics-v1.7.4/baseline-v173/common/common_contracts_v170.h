/* Vekto common helper contracts, v1.7.0 additions (ISA independent).  common_contracts.h (v1.6.x) is unchanged; include this file in
   addition to it.  Only contracts: faithfulness is evidenced by lib/common/check_v170.py (the ORIGINAL unaligned_load_u64 body and the
   real libc memcpy are executed).
   1. unaligned_load_u64 (src/xnnpack/unaligned.h:107, a helper with a C body): select the byte-array element type with exactly one of
      VEKTO_COMMON_BYTES_CHAR / VEKTO_COMMON_BYTES_UCHAR (the same macros as for unaligned_store_u16/u32).
   2. memcpy(dest, src, n) (libc): select exactly one of VEKTO_COMMON_MEMCPY_UU / _UC / _CU / _CC, where the first letter is the
      element type of the destination array and the second that of the source array (U = unsigned char cells, C = char cells).
      The destination is an undefined array whose head receives the n bytes; the source is a window [i, i+n) of an array that stays
      unchanged; the separating conjunction rules out overlap.  A byte is converted between the two cell views (mc_to_u / mc_to_s).
   size_t / uint64_t must agree with the other library headers (identical typedefs, as already done by the existing headers). */
#ifndef VEKTO_COMMON_CONTRACTS_V170_H
#define VEKTO_COMMON_CONTRACTS_V170_H
/*@ Import Coq Require Import CommonLib.CommonLib */
/*@ Import Coq Require Import CommonLib.CommonLibV170 */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::undef_full : Z -> Z -> Assertion)
               (UCharArray::full : Z -> Z -> list Z -> Assertion)
               (UCharArray::undef_full : Z -> Z -> Assertion)
               (le_word : list Z -> Z -> Z -> Z)
               (mc_window : list Z -> Z -> Z -> list Z)
               (mc_to_u : list Z -> list Z)
               (mc_to_s : list Z -> list Z) */
typedef unsigned long long size_t;
typedef unsigned long long uint64_t;
#if defined(VEKTO_COMMON_BYTES_CHAR)
uint64_t unaligned_load_u64(const void *address)
/*@ With (b : Z) (i : Z) (n : Z) (T : list Z)
    Require address == pointer_offset(b, i, char) && 0 <= i && i + 8 <= n && CharArray::full(b, n, T)
    Ensure __return == le_word(T, i, 8) && CharArray::full(b, n, T) */;
#elif defined(VEKTO_COMMON_BYTES_UCHAR)
uint64_t unaligned_load_u64(const void *address)
/*@ With (b : Z) (i : Z) (n : Z) (T : list Z)
    Require address == pointer_offset(b, i, unsigned char) && 0 <= i && i + 8 <= n && UCharArray::full(b, n, T)
    Ensure __return == le_word(T, i, 8) && UCharArray::full(b, n, T) */;
#endif
#if defined(VEKTO_COMMON_MEMCPY_UU)
void *memcpy(void *dest, const void *src, size_t n)
/*@ With (m : Z) (b : Z) (i : Z) (k : Z) (T : list Z)
    Require src == pointer_offset(b, i, unsigned char) && 0 <= i && i + n <= k && n <= m && UCharArray::undef_full(dest, m) * UCharArray::full(b, k, T)
    Ensure __return == dest@pre && UCharArray::full(dest@pre, n@pre, mc_window(T, i, n@pre)) * UCharArray::undef_full(pointer_offset(dest@pre, n@pre, unsigned char), m - n@pre) * UCharArray::full(b, k, T) */;
#elif defined(VEKTO_COMMON_MEMCPY_UC)
void *memcpy(void *dest, const void *src, size_t n)
/*@ With (m : Z) (b : Z) (i : Z) (k : Z) (T : list Z)
    Require src == pointer_offset(b, i, char) && 0 <= i && i + n <= k && n <= m && UCharArray::undef_full(dest, m) * CharArray::full(b, k, T)
    Ensure __return == dest@pre && UCharArray::full(dest@pre, n@pre, mc_to_u(mc_window(T, i, n@pre))) * UCharArray::undef_full(pointer_offset(dest@pre, n@pre, unsigned char), m - n@pre) * CharArray::full(b, k, T) */;
#elif defined(VEKTO_COMMON_MEMCPY_CU)
void *memcpy(void *dest, const void *src, size_t n)
/*@ With (m : Z) (b : Z) (i : Z) (k : Z) (T : list Z)
    Require src == pointer_offset(b, i, unsigned char) && 0 <= i && i + n <= k && n <= m && CharArray::undef_full(dest, m) * UCharArray::full(b, k, T)
    Ensure __return == dest@pre && CharArray::full(dest@pre, n@pre, mc_to_s(mc_window(T, i, n@pre))) * CharArray::undef_full(pointer_offset(dest@pre, n@pre, char), m - n@pre) * UCharArray::full(b, k, T) */;
#elif defined(VEKTO_COMMON_MEMCPY_CC)
void *memcpy(void *dest, const void *src, size_t n)
/*@ With (m : Z) (b : Z) (i : Z) (k : Z) (T : list Z)
    Require src == pointer_offset(b, i, char) && 0 <= i && i + n <= k && n <= m && CharArray::undef_full(dest, m) * CharArray::full(b, k, T)
    Ensure __return == dest@pre && CharArray::full(dest@pre, n@pre, mc_window(T, i, n@pre)) * CharArray::undef_full(pointer_offset(dest@pre, n@pre, char), m - n@pre) * CharArray::full(b, k, T) */;
#endif
#endif
