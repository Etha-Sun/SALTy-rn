# QCP 2.1.4: crashes, front-end gaps and usability problems encountered while verifying SIMD (NEON/RVV/AVX) kernels

**Target:** QCP verifier authors | **Severity:** low to medium individually (blocks VC generation; none of items 1-17 produced a wrong proof, but see item 6, flagged as a possible soundness issue). The two soundness issues are reported separately (by-value struct Require not consumed; inconsistent axiom `addr_of_arrow_field_inv`).

Version for all items: QCP 2.1.4, `--arch=64` unless noted. Environment: Coq as shipped with QCP. Fixed commit: none known. Items are ordered by importance. Minimal reproducers are given where we have them; otherwise TODO.

## Crashes (segmentation fault or fatal error)

### 1. Unreachable `record initializer`: `record initializer: local address not found`
```c
typedef struct V {unsigned int x;} V;
V make(void) /*@ Require emp Ensure store(&(__return.x),unsigned int,0) */;
void empty_if(int n)
/*@ Require n==0 && emp Ensure emp */
{if(n>0){V v=make();}}
```
`gcc -std=c11 -fsyntax-only` accepts it; QCP exits 1 with `record initializer: local address not found` (line 5). With the precondition changed to `n == 1`, QCP succeeds. A `for` loop with `n==0` fails the same way. The branch is unreachable; failing is unexpected. (Observed on the version we used last; TODO: confirm on the binary version recorded in the attached run.)

### 2. Segfault in whole-kernel NEON targets (rc 139 / -11), no diagnostic
(a) Outer `do-while` with a loop invariant, inside it a `for` with its own `Inv`, immediately followed by `if`: SIGSEGV. Inserting a no-op self-assignment (`bh = bh;`) between the `for` and the `if` makes it pass; a reduced 18-line probe exists but also differs from the passing variant in other ways, TODO: provide a clean single-change reproducer. A trace of a large case stopped after the outer `do` was re-entered while handling the already-resolved inner `Inv`; large cases crashed after about 940 s (not OOM, not stack size: still crashes with a 256 MiB stack). Possibly related to item 1; not shown.
(b) Mid-function `/*@ Assert ... */` that omits still-live locals (struct locals): SIGSEGV after tens of minutes to hours instead of "entailment not provable". Listing every local with `undef_data_at(&(x.sN))` fixes it. No small reproducer (bisection on a 1000-line unit: removing only the Assert makes the crash disappear). TODO: small reproducer.

### 3. `unsupported sizeof type 0` from the VC printer
Pointer arithmetic on a `void*` inside an annotation (`a0 + k`, `a0` a `void*`):
```
fatal error: unsupported sizeof type 0 at .../CoqPrint/CoqSacEntailmentPrinter.c 1121104:31
```
GNU C treats `void*` arithmetic as byte-wise; ISO C forbids it. Either is fine, but a printer abort is not. TODO: attach a self-contained toy program.

### 4. `Constant size is too large` on unsigned-to-signed 64-bit conversion
`ptrdiff_t k = (ptrdiff_t) size_t_value;` (or implicit): QCP exits 1 with `Constant size is too large`, the constant being `0x010000000000000000` (2^64), even when the value range is limited. A 5-line reproducer exists (implicit and explicit cast variants plus three passing controls). TODO: paste.

### 5. do-while with `unsigned long long` and `--n;`
```c
void probe(unsigned long long n)
/*@ Require 0<n && n<=100 Ensure emp */
{ do { --n; } /*@ Inv Assert 0<=n && n<100 */ while(n>0); }
```
`SimpleCtypeDeepCopy: unknown type tag <number>`. `n -= 1;`, `--n;` in a while body, and `int` do-while are fine. Pre-increment/decrement inside expressions (`while (--n != 0)`) and inline asm are not parsed.

## Wrong translation (possible soundness impact)

### 6. `for (; a; )` with `size_t`/pointer `a` is translated as `low32(a) != 0`
For `a` of type `size_t` (or `const float *`), `for (; a; )` yields the path condition `signed_last_nbits (a) (32) <> 0` (enter) or `= 0` (exit). `while (a)`, `&&`, `!`, and `!= 0` forms are fine, as is `long`. Consequence: a non-zero value with zero low 32 bits is treated as zero (e.g. a pointer reported to leave the loop). We did not construct a program where this proves a wrong conclusion. Example from the generated goal: `PreH5 : ((signed_last_nbits (a) (32)) <> 0)` for `for (a = n - 1; a; )`. TODO: attach `f1`/`f2` (for) vs `f3` (`a != 0`) 3-function reproducer.

### 7. `long` is 32-bit for contracts under `--arch=64`
`sizeof(long)` is 8, but the internal INT/UINT size is 4; a `long` parameter gets `signed_last_nbits(x, 32)` at the call site, whereas on LP64 targets `long` is 64-bit (stride 2^32 became 0). Also reported in our notes: `unsigned long` is 32-bit while `size_t` is 64-bit. TODO: reproducer files.

### 8. `double` to `int` conversion produces an ill-typed goal
`int n = floor(...)`, `return x;` with `x` double returning `int`, and `(int)x` generate `signed_last_nbits(retval, 32)` whose argument is `fp64` while the function takes `Z`; Coq type checking fails (rc 1). int to double works. TODO: reproducer.

## Front-end / output gaps
### 9. Float literals with a trailing dot
`0.f` is printed as `fp32_of_real (0.)`, `-0.f` as `fp32_neg (fp32_of_real (0.))`; `0.` is not a Coq token (`Lexer: Undefined token`). `-0.0f` prints fine. The sign is not lost. Reproducer (11 lines): `-0.f`, `-0.0f`, `0.f` stored through float pointers. TODO: paste.
### 10. Local float/double arrays
`const float table[2] = {1.0f, 2.0f};` inside a function: `fatal error: Unsupported array initializer element type`; `float table[8];` without initializer: `fatal error: Error: unsupported array type`. Local int arrays with initializers and file-scope `static const float` arrays work. Our notes also mention `XNN_ALIGN`/`__attribute__((aligned))` prefixes and trailing commas being rejected; TODO: confirm with a log.
### 11. Float/double array fields in local structs
`struct V { float s[64]; }; ... { struct V v; }` gives `cannot unify (Z -> Z -> list Z -> Assertion) with (Z -> Z -> list fp32 -> Assertion)`; `double` likewise; char/short/int/long work.
### 12. Whole-struct assignment with array fields
`*r = *a` for `struct { signed char s[N]; }` (N = 128, 256, 512): `record assignment: no target storage found`. Scalar-only structs work. TODO: paste the 6-line probe.
### 13. Pointer parameter type mismatch is fatal
A prototype parameter `const __m256i_u *` with a call-site argument `(const __m256i *)` is reported as a fatal error in our notes; the original QCP message was not preserved. TODO: reproduce and capture the message.
### 14. Reading an uninitialised struct local
Passing a never-assigned vector local to a callee whose Require demands `full(...)`: `Cannot derive the precondition of function ... ` (only `UndefStructPred` is available). Probably intended, but combined with item 15 there is no way to write the contract. TODO: attach the 15-line repro.

## Annotation language
### 15. Pure `||` in annotations
(a) in `Assert`/`Inv`: `every entailment post branch ... became inconsistent after solving`; (b) in `Require`: only the first disjunct is used (callee Require with `||` proves only the first disjunct at call sites; a top-level `||` yields `0 == 1`); (c) one disjunction per Assert, loop `Inv` with disjunction rejected (`The number of now assertions and loop inv pre assertions does not match.`). Wrapping the disjunction in a Coq function (`f(..) == 1`) or using a ghost variable works. TODO: minimal reproducers for (b) and (c) (not preserved).
### 16. A sound strategy rule breaks symbolic execution
Adding one core strategy (splits `CharArray::full(?p,?n,?l)` at a `store(?q,char,?v)` into three parts, with Coq proof) makes a later function fail with `the return proof obligation at line 98 became inconsistent after solving`; removing that rule fixes it. Root cause unknown; no kernel-independent reproducer. TODO.
### 17. Usability notes (not defects, listed for completeness)
`float*` offsets in annotations scale by `sizeof(float)`; unsigned variables are `Z` without `0 <=` facts; ghost-name capture for loop-modified variables not mentioned in `Inv` (no reproducer, TODO); `assert(batch % sizeof(int8_t) == 0)` leaves `Size_of` symbolic so the false branch is not excluded.

## Performance (FYI)
`sep_apply` pre-unification (atoms x atoms) took over an hour on a goal with about 100 cells; `entailer!` on 16-wide loop bodies took 6600-7200 s per VC; `infer()`-based pairwise strategies explode with many atoms (use shared `?p` patterns); whole-kernel symbolic execution took up to 13,775 s; single `coqc` peaks of 78 GB and 132 GB. Timings come from shared, heavily loaded machines (not a clean benchmark); TODO: provide one self-contained case if useful.
