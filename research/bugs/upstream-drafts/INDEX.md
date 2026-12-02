# Upstream bug report drafts (NOT SENT)

All drafts are unsent. Nothing has been posted, emailed or opened. Source records: `research/bugs/` (Chinese); DIV-001..003 are not bugs and have no drafts. XNN-005..008 are filed as one draft ("NaN behaviour not specified and inconsistent across ISAs").

| Draft | Target | Title | Evidence | Open TODOs |
|---|---|---|---|---|
| XNNPACK-01-vclamp-tail-order.md | google/XNNPACK | s8/u8 vclamp SIMD tail applies min/max in reverse order | Mostly complete: reproducer inputs, source locations, patch. Only NEON executed; other ISAs from reading | driver source; QEMU/compiler line; confirm kernel file names; re-verify on HEAD (last checked 2026-11-05) |
| XNNPACK-02-qu8-rdsum-rows-int-truncation.md | google/XNNPACK | qu8-rdsum NEON: `rows` truncated to `int` | Complete for the reproducer and reachability (source audit, not full operator run) | driver; QEMU version; exact diff vs HEAD and template |
| XNNPACK-03-rvv-tail-agnostic-accumulators.md | google/XNNPACK | RVV reductions use tail-agnostic accumulator updates (26 files) | Reproduced in QEMU with `rvv_ta_all_1s=true`; one concrete counterexample per file exists but only two are quoted. Real-silicon impact unknown | driver; QEMU command line and compiler flags; the other counterexamples; sibling-template exclusions were source-read only |
| XNNPACK-04-hvx-s8-reduce-max-float-return.md | google/XNNPACK | HVX `xnn_reduce_max_s8` returns float; UB on `int8_t` assignment | UBSan report plus source; no wrong output observed | exact input element; compiler/flags; diff on HEAD |
| XNNPACK-05-nan-behaviour-inconsistent-across-isas.md | google/XNNPACK | NaN behaviour inconsistent across ISAs (question) | Measured for items 1-4 (vexp exhaustive, vlog, rminmax 441 combos, minmax clamps); phrased as a question since there is no written NaN contract and maintainers said min/max NaN behaviour is not guaranteed (#441) | drivers for items 2-4; compiler versions; HVX untested; some siblings read-only |
| BOPT-01-u8-vclamp-params-layout.md | keaganchern/optimized-rvv-kernels | u8-vclamp params struct layout differs from XNNPACK | Mismatch confirmed by QEMU (x=1, min=0, max=1 gives 0 vs 1); the record text itself only gives the layout analysis | driver/logs, patch, build line, re-check on HEAD |
| BOPT-02-f32-f16-vcvt-nan-to-inf.md | keaganchern/optimized-rvv-kernels | f32-f16-vcvt maps NaN to Inf | Complete for the reproducer (all VLENs, 65536 random patterns) | patch not written; build flags |
| BOPT-03-qu8-vadd-minmax-narrowing.md | keaganchern/optimized-rvv-kernels | qu8-vadd: signed narrowing then unsigned saturation | Complete (three cases, UBSan for the third) | patch attachment; build flags |
| BOPT-04-qs8-vlrelu-multiplier-narrowing.md | keaganchern/optimized-rvv-kernels | qs8-vlrelu: multiplier 32768 becomes -32768 | Complete (two cases, 3 VLENs, 11 lengths) | patch not written; line numbers; driver |
| BOPT-05-qs8-vcvt-multiplier-and-saturation-order.md | keaganchern/optimized-rvv-kernels | qs8-vcvt: multiplier truncation and saturation order | Complete (three cases) | patch not written; line numbers; driver |
| QCP-B1-byvalue-struct-require-not-consumed.md | QCP authors | Soundness: by-value struct `where` leaves duplicate atoms, vacuous VC | Complete: 16-line reproducer plus Coq proof of a false postcondition; the proof was not re-run when the records were consolidated | re-run on the current QCP; exact command line; attach goal file |
| QCP-B2-addr_of_arrow_field_inv-inconsistent.md | QCP authors | Soundness: axiom `addr_of_arrow_field_inv` proves False | Complete: full Coq script | Coq version; check which QCP lemmas use the axiom |
| QCP-C-crashes-and-frontend-issues.md | QCP authors | Crashes, front-end gaps, usability (19 records merged) | Mixed: items 1, 5, 9-12 have inline or short reproducers; items 2b, 3, 4, 6-8, 13-16 have TODOs; item 13's original message was not preserved | many; see TODO markers. Consider splitting once reproducers are attached |

## Before sending

1. Re-run every reproducer on current upstream HEAD (XNNPACK, optimized-rvv-kernels) and on the latest QCP release. Fixed commits in the records are mostly "none": the pinned XNNPACK commit is `867d5a344790802ee067be62f572c2e2722bf6fb`; only XNN-001 was re-checked against master (2026-11-05). Drop or rewrite any item that no longer reproduces.
2. Replace each TODO: attach a self-contained driver, the exact compiler/QEMU command lines and logs; generate patches against HEAD.
3. Confirm no leftover internal material: server paths, user names, worker or message ids, tooling names, references to the research project. Drafts were written without them; recheck after editing. Attach reproducers as new files, not by copying from project directories (they may carry paths and metadata).
4. Real-hardware claims: XNN-003 depends on how silicon treats tail-agnostic lanes; say so rather than assert hardware failures. XNN-005 is a question, not a bug assertion; the NaN-contract evidence in the tests is weak.
5. Claims inferred but not run are labelled in the drafts (other ISAs in XNN-001; sibling templates in XNN-003; ppmm/spmm etc. in XNN-005); keep or remove them deliberately.
6. Coordinate XNN-001 with the existing PRs #11745 / #11339 and XNN-005 with issue #441 so that the reports are linked, not duplicates. Search for duplicates again before filing.
7. Tone: BOPT drafts address colleagues and ask rather than accuse; check the maintainers' preferred channel (issue vs PR vs email).

## Anonymity (double-blind ECOOP submission)

- Filing under the author's real name or a known account, or from a repository linked to the author, can de-anonymize the submission, especially if the reports mention formal verification, SIMD equivalence or the same bugs the paper lists. The optimized-rvv-kernels author is a known collaborator, so a report to them is the riskiest.
- Suggested timing: hold all reports until the double-blind phase ends (decision or camera-ready), unless a bug is time-critical. If sending earlier, use a neutral account with no link to the authors, avoid the project name, and do not describe the method (say "found by differential testing" or just describe the reproducer).
- The QCP reports (especially B1/B2) describe the research setting in more detail; hold them longest.
- The paper's bug list and these issues may be cross-referenced by reviewers; make sure the paper does not cite issue URLs that reveal identity during review.
- The user's approval is required before anything is sent.
