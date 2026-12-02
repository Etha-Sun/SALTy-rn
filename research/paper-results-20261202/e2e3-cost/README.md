# E2/E3 cost and outcome data (extraction 2026-12-02, read-only)

Files: `e2-table.csv`, `e3-table.csv`, `shared-infra.csv`, `intrinsics-library.md`, raw `intrinsics-counts.json`, `rechecks-status.json`.
Scripts (re-runnable, read-only on sources): `count_intrinsics.py`, `collect_rechecks.py`, `loc_count.py`, `build_tables.py`, `gen_intrinsics_md.py`
(order: count_intrinsics -> build_tables -> gen_intrinsics_md; no QCP/coqc/QEMU is run).

## Sources
- Root `build/e2e3-workers-20261106/`: `LEDGER.json` (generated 2026-11-23 16:38 UTC; per-run model, wall, tokens, est. USD from the Claude Code event logs), `APPROVAL*.json` (supervisor outcome, conditions, library/tool pins), `rechecks/<dir>/{pkg,run/status.json,check.log}` (supervisor clean-directory `check.py --jobs 32` reruns), `w*/work/REPORT.md`, `REQUEST-INTRINSIC.md`, `intrinsics-v1*/<isa>/*.h`.
- All agents in these workers are Claude (Sonnet 5.5 per ledger); no Codex JSONL exists for E2/E3.

## Extraction rules
- Missing = `NR`, not applicable = `N/A`, never 0. Nothing was estimated.
- **Agent cost is per worker, not per row.** A worker produced several rows (e.g. w35 = 4 packages, w36 = 4, w17 = 5, w12 = 2); every row repeats the WORKER TOTAL and carries `worker_rows_sharing_cost` / `worker_pairs_sharing_cost`. Do not sum rows. Per-row attribution is NR (runs were not split by package).
- `agent_wall_h` = sum over a worker's runs of (end - start); workers ran concurrently, so these sums are neither elapsed time nor CPU time and must not be added into a "total time".
- Tokens: in/out/cache-read/cache-write as in the ledger. `token_record = partial(lower bound)` for workers whose runs lack a final `result` event (marked `*` in LEDGER.md; output tokens are then under-counted). Costs are API-price estimates, not billing. Failed/retry runs are included (failed_runs column). Supervisor time and supervisor rechecks are NOT included.
- **Gate time**: `gate_wall_seconds` only when the rerun recorded it (`status.json: seconds` or started/finished). Older packages record only per-step seconds; those are given in `gate_step_seconds_sum` (aggregate of steps that ran in parallel; neither wall nor CPU) and wall is NR (some approvals give a rough wall in prose: `gate_time_note`). Gate times come from the supervisor relocated rechecks, i.e. a clean `--jobs 32` run; the worker's own runs and failed attempts are not in them. Concurrent load on the shared host inflates wall time.
- **Peak RSS**: NR everywhere. `check.py` does not record RSS; only isolated worker-report figures exist (w10: unit_goal.v 5.49 GB; w26: 31.3 GiB hit the 32 GiB cap on one VC in a dev run, 16.4 GB for the final contract; per-coqc caps 32-64 GiB).
- **Added proof LOC** (E2 rows): non-blank lines of `.v` files in the supervisor recheck copy of the package (`rechecks/<dir>/pkg`), excluding vendored `lib/`, `tools*`, `shim`, `dev`. `proof_hand_coq_loc` = every `.v` not emitted by QCP (lemma theories, tactics, witness, bridge, spec); `proof_unit_manual_loc` = `*_proof_manual.v` (QCP template filled by the agent, includes QCP preamble: upper bound, reported separately); `proof_qcp_generated_loc_excluded` = `*_goal.v`, `*_goal_check.v`, `*_proof_auto.v`, strategy goals, `Structs.v` (shown only to document what was excluded). Caveat: many "hand" files were emitted by agent-written generator scripts (chunk files, tactic tables), so "hand" means "not QCP-emitted", not "typed by hand". Packages differ in layout (older w06-w10 packages predate the v1.7 package format and are counted by the same rule with less certainty). Package copies are pkg-only (no .vo).
- **New intrinsics** (E2): number of table rows / `## R<n>` headings in the worker's `REQUEST-INTRINSIC.md` (requests accepted into library v1.7.x by w40). It counts variants and flags, not distinct final contracts; NR for w06-w10 (no such file; they wrote contracts under `work/contracts`). "Reused proof assets" is only the library/tool pin from the approval; reuse of lemmas across workers (e.g. w36 XtLib) was not quantified.
- E3 `difference_class`, `feasible_in_original_setting`, `native_qemu_reproduction` are taken from the APPROVAL notes and REPORT headers (condensed by hand; cite the REPORT for exact wording). `upstream_status` is NR (not in the ledger).
- Intrinsic counts: see `intrinsics-library.md` (declaration counts by regex).

## Gaps / caveats
- Ledger is a 2026-11-23 16:38 snapshot; w36 (and any later run) events written after it (w36 run26 ended 11-23 19:23 local file time) are not in the totals. w36 HVX x64 is not approved (QCP done, proof partial: 484/529 non-entail VCs in the last record) and has no gate row.
- Records lost with the dead server (vegeta) were not searched for; nothing was reconstructed. Where logs were absent, NR.
- E2 early round (w06-w10): HVX targets not done (qf32 not executable in QEMU) or NR (w09, w10); w10 gate dir has `check.log` PASS but no status.json (time NR).
- Several early E3 approvals (w02, w04, w12-w17, w21, w24) were re-issued as "v3" audit-fix packages; table uses the v3 recheck. Earlier superseded rechecks are ignored.
- w20 (duplicate of w12), w23 (survey only), w28 (vhswish, no proof package), w29 (no report), w03 (HVX probe) have no approved pair result.
- Approved results are conditional (conditions in `conditions_or_patch`/`outcome`); QCP partial correctness only; NaN payload bits not modelled (user-deferred P-NaN-bits).
- Shared costs: library (w30,w31,w32,w40), rule tool (w05,w41), audit (w18) in `shared-infra.csv`; other w00/w01/w03/w11 and w02 (probe that also yielded E3-22) are listed but w02 is counted in E3 (cost appears in both files: do not add).

## Aggregates (from LEDGER.json; worker totals, concurrent, estimates)
| group | workers | agent wall h (sum) | tokens incl. cache (M) | est. USD |
|---|---|---|---|---|
| E2 round 1 (w06-w10) | 5 | 168.7 | 1577 | 1197 |
| E2 round 2 (w33-w39) | 7 | 217.4 | 51454 | 7682 |
| E3 approved/refuted (w02,w04,w12-17,w19,w21,w22,w24-27) | 15 | 288.6 | 5313 | 2025 |
| E3 incomplete/other (w20,w23,w28,w29) | 4 | 20.1 | 287 | 134 |
| Shared infra (w30,w31,w32,w40,w05,w41,w18) | 7 | 72.4 | 8820 | 1858 |
| w00,w01,w03,w11 | 4 | 10.5 | 155 | 131 |
Tokens are dominated by cache reads (E2 round 2: 50.9 G cache-read vs 0.09 G output); report input/output/cache separately (columns in CSVs) rather than one total.

## Summary
- E2: 19 operation-variants (w06-w10: 5; w33-w39: x32-unpool, xx-pad, s8/u8-maxpool, x8/x16/x24/x64-transposec, x8-packw, vmulcaddc, qu8 vprelu/vpreluc/vrpreluc = 14). 29 (op, target) rows in e2-table.csv: 24 approved (RVV 18, HVX 6), 4 HVX not done or NR (w07-w10), 1 unfinished (x64-transposec HVX). All approvals are conditional (C-018 disjointness, params layout, over-read, ILP32 premise for HVX). x8-lut approval covers RVV+HVX in one package (2 rows share one gate run).
- E3: 20 approved pair rows (w17 contributes 5, w12 2): 19 equivalent under stated conditions or variants, 1 refuted outright (f32-vcmul, FMA fusion). Original (unconditioned) inequivalence recorded for 16 of the 20; vlrelu, vsqrt (read-slack conditions only), vcopysign and transposec (none) are the exceptions. 5 further workers (w20, w23, w28, w29, w03) yielded no approved pair.
- Library: 789 contracts at v1.7.6 (x86 147, NEON 207, RVV 372 per VLEN, HVX 55, common 8) from 335 at v1.
