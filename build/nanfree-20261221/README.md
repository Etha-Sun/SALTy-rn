# Float kernels re-proved without the no-NaN condition (2026-12-21)

These packages replace the conclusion, not the files, of the matching packages in
`build/e1-codex-20261111/`. The E1 versions of c19, c20, c21, c23, c24, c27 and c28 require
that no NaN appears (C-017b). The versions here have no condition on the float values.

| Package | Kernel | Relocated recheck |
|---|---|---|
| n19-f32-vadd | c19 | rc=0 |
| n20-f32-vsub | c20 | rc=0 |
| n21-f32-vmul | c21 | rc=0 |
| n23-f32-vdiv | c23 | rc=0 |
| n24-f32-vsqrt | c24 | rc=0 |
| n27-f32-vlrelu | c27 | rc=0 |
| n28-f32-vcmul | c28 | rc=0 |

- Claim: the original NEON kernel and the original optimized RVV kernel give outputs that are
  numerically equal or both NaN, at VLEN 128, 256 and 512. No kernel source is changed.
- Remaining limits: input and output regions do not overlap (C-018), fixed floating-point
  environment, partial correctness. NaN payload bits may differ.
- `n24-f32-vsqrt` does not run the self-check of the intrinsic library in its gate, because
  that check pins tool hashes from the previous server. See its `REPORT.md`.
- `recheck/recheck.log` records the rechecks, each run from a copy of the package in a new
  directory. Run directories are not committed.
- The `APPROVAL.json` files in the E1 packages still describe the older conditional result.
