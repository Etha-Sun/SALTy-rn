/* Vekto common helper contracts (ISA independent): XNNPACK src/xnnpack/unaligned.h stores.
   Select the byte-array element type with exactly one of VEKTO_COMMON_BYTES_CHAR / VEKTO_COMMON_BYTES_UCHAR.
   The helpers have C bodies (memory write through an unaligned typedef); the library only provides these contracts, and its
   difftest executes the original bodies (lib/common/difftest). */
#ifndef VEKTO_COMMON_CONTRACTS_H
#define VEKTO_COMMON_CONTRACTS_H
/*@ Import Coq Require Import CommonLib.CommonLib */
/*@ Import Coq Require Import CommonLib.FloorModel */
/*@ Extern Coq (fp64_of_Z : Z -> fp64) */
/* Standard libm, restricted to exactly representable integer values.
   The bound is 2^53-1. No NaN, infinity or non-integral input is covered.
   QCP double == is numerical equality (both zero signs compare equal). */
double floor(double x)
/*@ With (n : Z)
    Require -9007199254740991 <= n && n <= 9007199254740991 && x == fp64_of_Z(n) && emp
    Ensure __return == fp64_of_Z(n) && emp */;
/* R53 integer provider; the host implementation is in floor_i64.c. */
long long qcp_floor_i64(long long x)
/*@ Require -9007199254740991 <= x && x <= 9007199254740991 && emp
    Ensure __return == x@pre && emp */;
/* R53 unsigned provider; the host implementation is in floor_u64.c. */
unsigned long long qcp_floor_u64(unsigned long long x)
/*@ Require x <= 9007199254740991 && emp
    Ensure __return == x@pre && emp */;
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::undef_full : Z -> Z -> Assertion)
               (UCharArray::full : Z -> Z -> list Z -> Assertion)
               (UCharArray::undef_full : Z -> Z -> Assertion)
               (le_bytes_u : Z -> Z -> list Z)
               (le_bytes_s : Z -> Z -> list Z) */
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
#if defined(VEKTO_COMMON_BYTES_CHAR)
void unaligned_store_u16(void *address, uint16_t value)
/*@ With (m : Z)
    Require 2 <= m && CharArray::undef_full(address, m)
    Ensure CharArray::full(address@pre, 2, le_bytes_s(value@pre, 2)) * CharArray::undef_full(pointer_offset(address@pre, 2, char), m - 2) */;
void unaligned_store_u32(void *address, uint32_t value)
/*@ With (m : Z)
    Require 4 <= m && CharArray::undef_full(address, m)
    Ensure CharArray::full(address@pre, 4, le_bytes_s(value@pre, 4)) * CharArray::undef_full(pointer_offset(address@pre, 4, char), m - 4) */;
#elif defined(VEKTO_COMMON_BYTES_UCHAR)
void unaligned_store_u16(void *address, uint16_t value)
/*@ With (m : Z)
    Require 2 <= m && UCharArray::undef_full(address, m)
    Ensure UCharArray::full(address@pre, 2, le_bytes_u(value@pre, 2)) * UCharArray::undef_full(pointer_offset(address@pre, 2, unsigned char), m - 2) */;
void unaligned_store_u32(void *address, uint32_t value)
/*@ With (m : Z)
    Require 4 <= m && UCharArray::undef_full(address, m)
    Ensure UCharArray::full(address@pre, 4, le_bytes_u(value@pre, 4)) * UCharArray::undef_full(pointer_offset(address@pre, 4, unsigned char), m - 4) */;
#endif
#endif
