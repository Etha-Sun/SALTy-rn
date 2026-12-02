# W40: unified intrinsic library maintainer for the E2 additions (supervisor, 2026-11-13)

You are the library maintainer for this round. You are the only one allowed to write intrinsic specs, and only inside your own work directory. The published versions under `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.6.6/` (and `intrinsics-v1.6.7/` once it appears) are read-only. The supervisor publishes your candidate after an independent recheck.

## Inputs (read all of them first; one batch, deduplicate)
- `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w33-e2-x32unpool/work/REQUEST-INTRINSIC.md`
- `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w34-e2-xxpad/work/REQUEST-INTRINSIC.md`
- `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w35-e2-maxpool/work/REQUEST-INTRINSIC.md` (including the `mixed_full` load variants: the supervisor approves adding them as library contracts instead of strengthening input conditions)
- `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w36-e2-transposec/work/REQUEST-INTRINSIC.md` (the RVV SEW 8/16/64 strided-segment family with NF ≤ 4, `_ustride` versions)
- `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w38-e2-vmulcaddc/work/REQUEST-INTRINSIC.md`
- `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w39-e2-qu8vprelu/work/REQUEST-INTRINSIC.md`
- w37 x8-packw's list is in `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w37-e2-x8packw/work/PLAN.md` section 4: x86 5 intrinsics + `unaligned_load_u64`, RVV 6 intrinsics + the sparse segment-store resource shape and its join lemma; HVX `unaligned_load_u64`/`unaligned_store_u64`.
- Existing conventions: the library `README`s, `DESIGN-w30/w31/w32-*.md`, `INTRINSICS-COMMON.zh-CN.md`, `INTRINSICS-RULINGS.zh-CN.md` (the 26 rulings are binding), and the history in `w30-intr-x86/` and `w32-intr-rvv-hvx/`.

## Rules
1. Write each spec in the same style as its neighbours: X-C out-parameter form for x86, provider form for RVV with the three VLEN headers (128/256/512), HVX in `hvx/`. Every new spec gets a bit-exact differential test against the real instruction: gcc/clang native for x86, `qemu-riscv64-static` at VLEN 128/256/512 for RVV, `qemu-hexagon-static -cpu v67` plus QEMU 11.1.3 v73 for HVX. Include edge cases (sign extremes, all tail lengths, misaligned addresses where the request says so).
2. Memory-view variants (32-bit word views of byte stores, `uint32_t`/`uint16_t`/`uint64_t` HVX UVector element types, `mixed_full` partially initialised loads) are added as flags or new names. **Do not change any existing spec's text or meaning.** Every existing gate must still pass.
3. No new axioms, no `Admitted`. Coq models go into the existing model files or new ones checked by the gate.
4. If a request is wrong, unnecessary, or not implementable, say so in REPORT and give a reason; do not silently skip it. Do not add things nobody asked for.
5. Base: start from a copy of v1.6.6 in `work/intrinsics-v1.7.0/`. The Codex common-library maintainer is preparing v1.6.7, which changes only the libm pin: the system glibc was upgraded on 11-12, and the v1.6.6 common checker now stops with `pin tool libm`. When `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.6.7/` exists, rebase onto it. Until then, run the common part of your gate against your own copy; report the pin failure as an environment issue and do not edit the pin yourself.
6. Use `--jobs 32` with a finite `timeout` on every command. Finite memory per process. Clean up processes. English only in C files and specs.

## Deliverable
`work/intrinsics-v1.7.0/` with a regenerated `SHA256SUMS`, a full library gate run from an empty directory with rc=0 and its logs, and `work/REPORT.md`. REPORT contains a table with one row per requested item: requester, name, delivered/refused/needs-ruling, spec location, and differential test counts. The supervisor will copy the package, rerun the gate, and publish it.
Order of work: the RVV and x86 items that unblock w39, w38, w34 and w33 first, then w35, then the w36 family, then w37. If quota or time runs short, publish what passes and list the rest.
