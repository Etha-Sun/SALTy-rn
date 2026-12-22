/* Vekto common helper contracts, v1.7.1 addition (ISA independent).  common_contracts.h and common_contracts_v170.h are unchanged.
   qcp_conv_u64_s64(x): the provider the rule tool v1.23 substitutes for the explicit conversion `(long long) x` (also ptrdiff_t / int64_t)
   of a 64-bit unsigned value (QCP-017: QCP 2.1.4 cannot translate the conversion).  Bodyless: the result is conv_u64_s64(x), i.e. the value
   modulo 2^64 read as two's complement (C11 6.3.1.3p3 gives an implementation-defined result; gcc, clang and all target ISAs of the project
   define it this way: environment premise "two's complement targets", class G in the ledger of a user).  Faithfulness evidence:
   lib/common/check_v171.py compiles the original conversion with gcc/clang (x86-64) and runs it under qemu for riscv64, aarch64, hexagon.
   Lemmas in CommonLibV171.v: conv_u64_s64_lt / _ge / _disj (the explicit disjunction of the first request) / _range / _mod. */
#ifndef VEKTO_COMMON_CONTRACTS_V171_H
#define VEKTO_COMMON_CONTRACTS_V171_H
/*@ Import Coq Require Import CommonLib.CommonLibV171 */
/*@ Extern Coq (conv_u64_s64 : Z -> Z) */
long long qcp_conv_u64_s64(unsigned long long x)
/*@ Require emp
    Ensure __return == conv_u64_s64(x@pre) && emp */;
#endif
