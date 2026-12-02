# Measuring the RVV performance impact of minimal fixes: feasibility and prototype

Date 2026-12-02. Everything here runs in user space (zig cc + QEMU user). Scripts: `run_proto.sh`, `count_insns.py`; data: `results.csv`, `mix.txt` (per-mnemonic dynamic mix); sources: `src/` (copies of Bopt original and Bopt_fixed from the e1-codex packages, plus a small self-contained harness `main.c` per kernel).

## 1. What was found

| Option | Usable without root? | Notes |
|---|---|---|
| QEMU TCG plugins (libinsn, howvec) | No | The 11.1.3 Debian `.deb` extraction (`tools/qemu-11.1.3-dl/x`) has no `-plugin` option and no plugin .so; 7.2 static has none either. Not buildable without sources/downloads. |
| `-one-insn-per-tb -d in_asm,exec,nochain` | Yes (works on 11.1.3) | One `Trace` line per executed instruction, `IN:` blocks give the mnemonic. Counting restricted to the kernel symbol's PC range. This is what the prototype uses. |
| `-cpu rv64,v=true,vlen=N,elen=64,vext_spec=v1.0` | Yes | VLEN 128/256/512 all work. |
| llvm-mca / llvm-objdump / riscv binutils | Absent | Host `objdump -i` has no riscv target; zig ships neither. `readelf -sW`/`-S` (generic ELF) work for symbol sizes, which gives static code size. Disassembly comes from the QEMU `in_asm` log. |
| gem5 / spike / FireSim / Saturn RTL | Absent | Not on disk, not downloadable under the rules. |
| Keagan's repo (optimized-rvv-kernels@80feb4564) | Not on disk | Only `research/project-plan-20261102/KEAGAN-FINAL-SOURCE-INVENTORY.json` (blob hashes; `preoptimization_rvv: null`). Benchmark harness and B0 sources are therefore unavailable here; the E1 packages hold only Bopt, A (NEON) and a functional harness (64-element, scalar-gold compare), not a timing harness. |

## 2. What QEMU can and cannot say

Dynamic instruction counts under QEMU are a deterministic proxy for work issued (instruction count, vector instruction count, vsetvli count, dependence on VLEN through loop trip counts). They are NOT cycle timing: QEMU TCG has no pipeline, chaining, VLSU, or memory model; a vector instruction costs the same as a scalar one in the count, while on Saturn or any real core LMUL, element width and operation type change latency/throughput by large factors. Wall-clock time under QEMU is meaningless for this purpose. Counts can bound or explain a difference (e.g. "+2 vector ops per iteration"), not quantify a speedup.

## 3. Prototype results (c13 and c30, -O2 -fno-inline, zig cc riscv64-linux-musl +v)

`-fno-inline` only keeps `test_rvv` a separate function so its PC range can be isolated. Counts are for the kernel function only (`results.csv`). N is the batch in bytes. Identical harness and inputs for original and fixed. vector = v* instructions excluding vsetvl*; vset counted separately; total includes all.

c13-qu8-vadd (Bopt original vs Bopt_fixed-saturation), N=1024:

| VLEN | total orig -> fixed | vector orig -> fixed | static bytes |
|---|---|---|---|
| 128 | 643 -> 706 (+9.8%) | 353 -> 417 (+18%) | 420 -> 448 (+28) |
| 256 | 339 -> 370 (+9.1%) | 177 -> 209 (+18%) | same |
| 512 | 187 -> 202 (+8.0%) | 89 -> 105 (+18%) | same |

Cause (mix.txt, VLEN 256, 16 main-loop iterations): `vnsra.wx` is replaced by `vnclip.wx` (same count) and `vsadd.vx` + `vmax.vx` are added per chunk (+32 vector ops), plus one `csrrwi` (vxrm write) and some scalar setup changes. N=64 shows 54 -> 55 total at VLEN 256 (tail dominated). Important caveat: the ORIGINAL c13 Bopt computes a different result (checksums differ, outputs are wrong for saturating inputs), so this is the cost of correctness, not of an equivalent rewrite. vnclip may have a different latency than vnsra on real hardware; counts cannot show that.

c30-u8-vclamp (struct fields uint8_t -> uint32_t), N=1024: identical dynamic counts at all VLEN (119/63/35 total, 39/19/9 vector); the only difference is two `lbu` becoming `lw` (same count), static 112 -> 110 bytes. Outputs identical. Expected real-hardware impact: none beyond the caller's params struct size (8 bytes vs 2), which is outside the kernel loop.

Reproduce: `./run_proto.sh` (about 1 minute, one process, tiny memory).

## 4. Recommended protocol for the 8 fixed kernels

Tier 1 (feasible now, done for 2 of 8): for each of c05, c07, c08, c13, c15, c16, c17, c30 build Bopt original and Bopt_fixed with the same flags, with a per-kernel timing-free harness (fixed seeded inputs, representative shapes from the XNNPACK benchmark sizes rather than 64 bytes), VLEN 128/256/512, report static bytes, total/vector/vset dynamic counts and the per-mnemonic diff. Report the diff of the instruction mix, and state for each fix whether the loop body changed (c13, c08, c16-type saturation/zero-point fixes: yes; c30: no; c05: Bopt unchanged by approval, so verify with `cmp` of the source and identical binaries; the A-side fix does not touch RVV). For c05 the check is trivial: compile both and confirm byte-identical output. For c17 (padding) separate the changed path (edge/padding) from the steady-state loop; counts must be reported for shapes that exercise the changed path.
Also run the equivalence harness for both variants and say explicitly when the original Bopt is semantically different (c13): then "retention" T(Bopt)/T(Badmitted) compares unequal functions.

Tier 2 (optional, no hardware): a static throughput model per mnemonic using the published Saturn/Shuttle configuration if Keagan supplies the per-op cost table: weight the instruction-mix diff from Tier 1. Label it a model estimate, never a measurement.

For the F2 figure (S_opt = T(B0)/T(Bopt), S_admitted = T(B0)/T(Badmitted)): B0 sources are not on disk, so no S can be computed here. With Tier 1 only, F2 can show the second bar equal to the first for unchanged Bopt (c05, c30 by identical instruction counts) and a retention ratio in instruction-count terms for changed kernels (c13: about 1.09x more dynamic instructions), clearly labeled as an instruction-count proxy. Real S_opt and S_admitted need cycle counts.

## 5. Needs a user decision

1. Access to Keagan's Saturn+Shuttle/FireSim setup (or his raw cycle results) to measure T(B0), T(Bopt), T(Badmitted). Without it, the paper can only claim instruction-count proxies for fixes.
2. Real RVV hardware (e.g. a board such as a K1/C910-class device; none known on this server) as an alternative; its microarchitecture differs from Saturn, so results would not be Saturn numbers.
3. Whether to fetch the optimized-rvv-kernels repo (git clone) to obtain B0 and the harness; not done here because downloads are not allowed for this task.
4. Whether a Tier 2 weighted model is acceptable in the paper at all.

## 6. Tier 1 extended to all 8 fixed kernels (results-all.csv)

Run: `./run_all.sh` (about 2 minutes, sequential, tiny memory), then `python3 -I summarize.py`. Per kernel, 3 shapes; each run is original Bopt vs Bopt_fixed with identical harness (`src/<kernel>/main.c`) and seeded inputs, zig cc -O2 -fno-inline (the flag only keeps `test_rvv` a separate function; inlining would hide the PC range), QEMU 11.1.3, VLEN 128/256/512. Elementwise kernels: N = 37 (tail-heavy), 1024, 16384 bytes. Pooling (c05, c07): P x K x C = 1x5x11, 4x9x70, 8x25x260. c17: G,NC,KC,EB = 1,5,5,3 (odd NC and padding path), 1,32,48,2, 2,129,100,1 (bias non-null). Columns of `results-all.csv`: kernel, shape, variant, vlen, total/vector/vset dynamic instructions in `test_rvv`, static bytes of `test_rvv`, FNV checksum of the output buffer. `mix-all.txt` has the per-mnemonic mix. "Outputs match" compares orig vs fixed only; there is no scalar gold here (the XNNPACK scalar references are not on disk), so a "yes" on random inputs does not prove the original is correct (see c08).

| kernel | shape | total insns orig->fixed at VLEN 256 | delta total % (128/256/512) | delta vector % (128/256/512) | static bytes | outputs orig==fixed (all VLEN) |
|---|---|---|---|---|---|---|
| c05-maxpool | P=1;K=5;C=11 | 102 -> 102 | +0.0/+0.0/+0.0 | +0.0/+0.0/+0.0 | 322 -> 322 | yes |
| c05-maxpool | P=4;K=9;C=70 | 552 -> 552 | +0.0/+0.0/+0.0 | +0.0/+0.0/+0.0 | 322 -> 322 | yes |
| c05-maxpool | P=8;K=25;C=260 | 5232 -> 5232 | +0.0/+0.0/+0.0 | +0.0/+0.0/+0.0 | 322 -> 322 | yes |
| c07-argmaxpool | P=1;K=5;C=11 | 118 -> 136 | +15.3/+15.3/+15.3 | +22.7/+22.7/+22.7 | 350 -> 418 | yes |
| c07-argmaxpool | P=4;K=9;C=70 | 1024 -> 1525 | +50.5/+48.9/+44.8 | +35.7/+35.7/+35.7 | 350 -> 418 | yes |
| c07-argmaxpool | P=8;K=25;C=260 | 13452 -> 22689 | +69.0/+68.7/+68.2 | +45.1/+45.1/+45.1 | 350 -> 418 | yes |
| c08-qs8-vadd | N=37 | 45 -> 45 | +1.6/+0.0/+0.0 | +8.7/+8.3/+8.3 | 150 -> 150 | yes |
| c08-qs8-vadd | N=1024 | 330 -> 345 | +4.9/+4.5/+3.9 | +9.1/+9.0/+9.0 | 150 -> 150 | yes |
| c08-qs8-vadd | N=16384 | 4890 -> 5145 | +5.2/+5.2/+5.2 | +9.1/+9.1/+9.1 | 150 -> 150 | yes |
| c13-qu8-vadd | N=37 | 54 -> 55 | +4.1/+1.9/+1.9 | +17.4/+16.7/+16.7 | 420 -> 448 | yes |
| c13-qu8-vadd | N=1024 | 339 -> 370 | +9.8/+9.1/+8.0 | +18.1/+18.1/+18.0 | 420 -> 448 | NO |
| c13-qu8-vadd | N=16384 | 4899 -> 5410 | +10.5/+10.4/+10.3 | +18.2/+18.2/+18.2 | 420 -> 448 | NO |
| c15-qs8-vlrelu | N=37 | 22 -> 26 | +18.2/+18.2/+18.2 | +20.0/+20.0/+20.0 | 394 -> 390 | yes |
| c15-qs8-vlrelu | N=1024 | 227 -> 227 | +1.9/+0.0/-3.1 | +8.5/+7.1/+4.5 | 394 -> 390 | yes |
| c15-qs8-vlrelu | N=16384 | 3227 -> 3347 | +3.9/+3.7/+3.4 | +9.9/+9.8/+9.6 | 394 -> 390 | yes |
| c16-qs8-vcvt | N=37 | 25 -> 29 | +16.0/+16.0/+16.0 | +33.3/+33.3/+33.3 | 132 -> 164 | yes |
| c16-qs8-vcvt | N=1024 | 118 -> 137 | +15.8/+16.1/+16.7 | +33.3/+33.3/+33.3 | 132 -> 164 | yes |
| c16-qs8-vcvt | N=16384 | 1678 -> 1937 | +15.4/+15.4/+15.5 | +33.3/+33.3/+33.3 | 132 -> 164 | yes |
| c17-x32-packw | G=1;NC=5;KC=5;EB=3 | 115 -> 114 | -0.9/-0.9/-0.9 | -6.7/-6.7/-6.7 | 662 -> 658 | NO |
| c17-x32-packw | G=1;NC=32;KC=48;EB=2 | 628 -> 627 | -0.1/-0.2/-0.2 | -0.3/-0.6/-0.8 | 662 -> 658 | yes |
| c17-x32-packw | G=2;NC=129;KC=100;EB=1 | 9109 -> 9108 | -0.0/-0.0/-0.0 | -0.0/-0.0/-0.1 | 662 -> 658 | NO |
| c30-u8-vclamp | N=37 | 21 -> 21 | +0.0/+0.0/+0.0 | +0.0/+0.0/+0.0 | 112 -> 110 | yes |
| c30-u8-vclamp | N=1024 | 63 -> 63 | +0.0/+0.0/+0.0 | +0.0/+0.0/+0.0 | 112 -> 110 | yes |
| c30-u8-vclamp | N=16384 | 903 -> 903 | +0.0/+0.0/+0.0 | +0.0/+0.0/+0.0 | 112 -> 110 | yes |

Per-kernel reading (all numbers are instruction-count proxies, not cycles):

- c05-maxpool: only A was fixed. The Bopt source is byte-identical to Keagan's blob (`git hash-object` = d7428801..., the hash in KEAGAN-FINAL-SOURCE-INVENTORY.json) and the compiled `test_rvv` machine code is identical in all builds (`c05-identity.txt`). No RVV impact, confirmed.
- c30-u8-vclamp: dynamic counts identical; only `lbu` -> `lw` for two parameter loads; 2 bytes smaller. No loop-body impact.
- c17-x32-packw: fix replaces `vsseg2e32` + undefined-tuple build with a strided `vsse32` and widens one tail store. Counts are -0.9% / -0.2% / -0.0% (slightly fewer instructions) and 4 bytes smaller. Outputs differ for two shapes (padding cells), so the delta is the cost of correctness. A segment store versus a strided store may have very different throughput on real hardware; counts cannot show it.
- c13-qu8-vadd: +9% to +10% total, +18% vector at N >= 1024 (vnsra -> vnclip, added vsadd + vmax). Original gives wrong outputs on saturating inputs (N=1024, 16384), so this is the cost of correctness. At N=37 the inputs do not hit the bug (outputs match).
- c08-qs8-vadd: +4% to +5% total, +9% vector (one extra `vsadd.vx` per chunk). Outputs match on these random inputs, which do not trigger the original zero-point-saturation bug; the fix is still the cost of correctness for inputs that do.
- c15-qs8-vlrelu: +0 to +4% total (+18% at N=37 where setup dominates), +5% to +10% vector: negated multipliers need one added `vrsub.vx` per chunk. At VLEN 512, N=1024 the total even drops by 3% (loop trip structure), so small-N deltas are shape-dependent.
- c16-qs8-vcvt: +15% to +17% total, +33% vector (vrsub + vsll + vsadd on i16 instead of one vsmul-premultiplied path), static +32 bytes.
- c07-argmaxpool: the largest effect: +15% (small), +45..50% (mid), +68..69% (large) total instructions, +23..45% vector, +68 static bytes. Mechanism (mix-all.txt): `vfmax.vv` is replaced by a second `vmerge.vvm`, and the LMUL=8 kernel then keeps more mask/data groups live; the zig/LLVM build spills whole vector groups (`vs8r.v`/`vl8re8.v` 440 -> 1320 each) plus `csrrs`/`slli`/`sub` address work. Vector op count of the algorithm itself is unchanged (same vle/vmerge/vmflt counts); the growth is compiler register spilling at this toolchain, so it may differ with Keagan's compiler version or flags and with Saturn's vector register file. Treat as a flag that the c07 fix may carry a real cost, to be checked with the same toolchain Keagan used.

Summary for F2 (instruction-count proxy only): no impact for c05 and c30; small (below 1%) for c17; moderate (4% to 17%) for c08, c13, c15, c16; potentially large for c07 (tool-chain dependent). Weighting by real per-op cost still needs cycle data (section 5).
