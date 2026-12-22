# intrinsics v1.7.3 (addition on top of v1.7.2, for w36 x64 AVX)

Addition only. RVV, HVX, NEON, common files are byte-identical to v1.7.2; the x86 files change only by the new flag (see the list at the end of `REPORT-v173.md`).

## L3: x86 `_mm256_loadu_si256` with an `Int64Array` view, flag `VEKTO_X86_LOADU_SI256_I64`

Same shape as `_I32` / `_U32`; exclusive with the byte, `_I32` and `_U32` views (the default byte variants are excluded when the flag is set; `#error` if combined with `_I32` or `_U32`):
```
void qcpo__mm256_loadu_si256(__m256i *qcp_r, const __m256i_u *a0)
/*@ With (b : Z) (i : Z) (n : Z) (T : list Z)
    Require a0 == pointer_offset(b, i, long long) && 0 <= i && i + 4 <= n && Int64Array::full(b, n, T) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure Int64Array::full(b, n, T) * UIntArray::full(qcp_r@pre->s, 8, x86_mm256_loadu_si256_i64(T, i)) */;
```
`x86_mm256_loadu_si256_i64 T i`: lane j (0..3) of the loaded register = cell `T[i+j]` (a signed 64-bit value) in two's complement, little endian: word `2j` = `T[i+j] mod 2^32`,
word `2j+1` = `(T[i+j] / 2^32) mod 2^32` (floor division). `Int64Array::full` is declared in the Extern list of the header.

Evidence: memory difftest `loadu_si256_i64` (120 cases x 6 builds: gcc / clang x -O0/-O2/-O3, offsets 0..3 of an int64 buffer ending exactly at a PROT_NONE page, values 0, -1, -2, 1,
INT64_MIN, INT64_MAX, +-2^32, +-2^31, 0xFFFFFFFF, +-0xFFFFFFFF, a pattern and random 64-bit values), checked by vm_compute against the Coq function; QCP witness `x86/witness/i64flag.c`
(a 7-cell `long long` table, the call `/*@ where b = table, i = 2, n = 7, T = T */`) symbolically executes and its goal compiles (gate G3c); config `i64` of the QCP front-end gate (G3).
The named-spec header `x86_named_contracts.h` is unchanged (no `i64` named spec: the request asks only for the exclusive flag).
