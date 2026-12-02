# intrinsics v1.7.2 (additions on top of v1.7.1, for w37 x8-packw)

Additions only. HVX, common, NEON files and every v1.7.1 text of x86/RVV are unchanged (x86: gate G1c with `x86/baseline-v171/`; RVV: the old declarations of every
header are pinned as before). Full gate: `gate/run-gates.sh <package dir> <EMPTY run root>`.

## L2: RVV `qcp_p_vreinterpret_v_u32m2_u8m2` (three VLENs)

Whole-register little-endian byte view of an `LMUL=2` u32 register, same contract and named function as `vreinterpret_v_u32m8_u8m8`
(`rv_vreinterpret_u32_u8`: u8 lane `4i + t` = byte `t` of u32 lane `i`; all lanes, no `vl`). Cells: `UIntArray` with `VLEN/16` cells in, `UCharArray` with `VLEN/4` cells out.
Difftest: byte-order discriminator patterns (zero, all ones, `0x01020304`, `0x04030201 ^ (j << 28)`, one-hot bytes) plus random, on qemu 7.2 / 11.1.3 / all-ones tail at VLEN 128/256/512.
QCP caller unit `v172_bias`: `vle32_v_u32m2` -> reinterpret -> `vse8_v_u8m2`, symbolic execution at the three VLENs.

## L1: x86 `_mm256_loadu_si256` with a `UIntArray` (uint32_t) view

New Coq function `x86_mm256_loadu_si256_u32 T i` (lane j = `T[i + j]`, cells are unsigned 32-bit values) and two ways to select the view:

1. **Flag `VEKTO_X86_LOADU_SI256_U32`** (same shape as `_I32`, exclusive): the default spec becomes
   `a0 == pointer_offset(b, i, unsigned int) && 0 <= i && i + 8 <= n && UIntArray::full(b, n, T) * UIntArray::undef_full(qcp_r->s, 8)`,
   result `UIntArray::full(qcp_r@pre->s, 8, x86_mm256_loadu_si256_u32(T, i))`. Replaces the byte variants and cannot be combined with `_I32` (`#error`).
2. **Both views in one unit, chosen per call site** (what x8-packw needs: 1 call site with `uint32_t` data, 16 with `int8_t` bytes): include the new optional header
   `x86/x86_named_contracts.h` after `x86_contracts.h`. It declares two NAMED specs of `qcpo__mm256_loadu_si256`: `bytes` (the text of the selected `VEKTO_X86_BYTES_CHAR` /
   `_UCHAR` variant) and `u32`. Every call site then names its spec and binds the ghost variables:
   ```
   qcpo__mm256_loadu_si256(r1, (const __m256i_u *)(w + 8)) /*@ where(bytes) b = w, i = 8, n = N, T = T */;
   qcpo__mm256_loadu_si256(r2, (const __m256i_u *)(bias + 1)) /*@ where(u32) b = bias, i = 1, n = M, T = B */;
   ```
   Once the header is included, QCP refuses an unnamed call of this function ("Cannot find the with variable ... in spec u32"), so all 17 call sites need a `where(...)`.
   The other `where` rules of the library (ghost variables bound at the call site) apply. QCP witness units in `x86/witness/{named_uchar,named_char,u32flag}.c`
   run through symbolic execution and compile their goals (gate G3c); gate G3d checks that the named specs are the default variant texts under a name.

Differential test: 120 cases (offsets 0..19, cells 0, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 1, random) on a buffer ending at a PROT_NONE page, 6 builds (gcc / clang, -O0/-O2/-O3).
