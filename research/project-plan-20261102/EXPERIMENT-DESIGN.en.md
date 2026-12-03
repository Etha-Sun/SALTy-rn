# Core experiments and case studies for the paper

> English translation of [EXPERIMENT-DESIGN.zh-CN.md](EXPERIMENT-DESIGN.zh-CN.md), translated 2026-12-03. The Chinese file is the source; if the two differ, the Chinese file is right. Linked documents are in Chinese unless noted. "The user" means the project owner who directs the agents. This is the design as written in early November; for results see [RESULTS-DRAFT.en.md](../paper-results-20261202/RESULTS-DRAFT.en.md).

Sections, empty tables and figure layouts are in the [paper draft plan (for review)](PAPER-PLAN-FOR-REVIEW.zh-CN.md); LaTeX is created only after the user approves that plan.

2026-11-03. This is the current experiment design proposed by the user and the baseline for later planning; the sample list, budget and acceptance configuration are still to be frozen. This file does not claim that any new experiment is complete and does not start workers. Execution follows the [key policy](KERNEL-EXECUTION-POLICY.zh-CN.md). This plan takes precedence over the 40-kernel main experiment and the four-ISA pilot in the older documents of this directory; the old records are kept as historical evidence.

## The four core experiments proposed by the user

| Group | Plan | Value to show |
| --- | --- | --- |
| E1 | Verify the equivalence of 35 NEON → RVV kernel optimizations | Verifiable optimization |
| E2 | Choose 5 AVX kernels and translate them to RVV and Hexagon; prefer operations that have no counterpart yet in RVV/HVX/NEON | Ability to migrate and verify new operations and new backends |
| E3 | Cross-check XNNPACK's existing implementations for different ISAs; for real differences, find exact counterexamples and boundaries, and try to draft the related PRs | Correctness value: finding potential errors and clarifying contracts |
| E4 | Attempt one application-level case; the ideal goal is to migrate a complete small NEON program to RVV and verify equivalence | From single kernels to program composition |

The user also asked for result analysis, for example three case studies. What follows is the assistant's suggested refinement of the design. It is not a measured result.

## The unifying question of the paper

Under explicit input contracts with a stated source, can the replaceability of real SIMD-optimized implementations be verified independently, and can that capability be extended to new backends, to consistency review of existing libraries, and to small programs?

Three claims to test: real optimized code can be kept as is and still get a proof; shared semantics and proof assets can be reused for new tasks; equivalence checking gives reviewable diagnoses of differences and, when the composition conditions hold, supports program-level replacement. If success depends on heavy rewriting, if every item needs many special cases, if the counterexamples are all model errors, or if application composition does not close, the conclusions should be narrowed accordingly. The number of ISAs and the common spec are not themselves the novelty.

## E1: 35 real optimized kernels

- The user has confirmed that we only verify Keagan's existing final optimized artifacts and do not rerun the optimization. The source is [optimized-rvv-kernels @ 80feb4564](https://github.com/keaganchern/optimized-rvv-kernels/tree/80feb4564cb470de301062109b6f89db672bdf9d) (English); this round checked 35 C files, see the [source inventory](KEAGAN-FINAL-SOURCE-INVENTORY.json). The target set is not filtered by which proofs succeed. The paired source NEON, the pre-optimization RVV and the harness are still to be bound.
- For performance, Keagan's Saturn + Shuttle / FireSim target and protocol come first. Configurations that cannot be reproduced are reported explicitly, and the study stays internally consistent. Where the external optimization cost has no record, write NR; do not infer it from the verification cost. Authors, system name and the relation between the projects are in the [positioning note](PAPER-POSITIONING-AND-METADATA.zh-CN.md).
- First freeze the selection rule and the list of 35 items, covering different structures; do not just pick the 35 whose proofs finally succeed. Report all targets and the separate denominators: success, counterexample, unfinished, environment failure, and so on.
- Check and record the identity of `A: original NEON`, `B0: pre-optimization RVV (if available)` and `Bopt: the actual final optimized RVV`. Historical intermediate versions cannot stand in for Bopt.
- The core goal is `A ≈ Bopt`. To claim separately that the optimization step preserves semantics, we also need `B0 ≈ Bopt`, or both must meet a sufficiently definite common specification on the same domain. If B0 does not exist, do not invent a comparison.
- Measure B0 and Bopt on the same RVV platform and configuration. If verification requires fixing Bopt, keep the fixed version separately as Bfix and report the Bopt→Bfix change and its performance. The verified version and the measured version must be the same; a fast version with a correctness problem is labelled separately.
- The main table includes the whole-kernel guarantee, whether the code was kept as is, modifications and contract revisions, time and tokens, reuse, performance gain and uncertainty. Do not use a cross-hardware NEON/RVV speed ratio on its own to attribute merit to a method.

## E2: extension to 5 AVX operations

- Following the user's wording, the plan is 5 different operations, each migrated to RVV and HVX, so at most 10 source→target relations. The number of operations, target implementations and proofs are counted separately; this is not counted as 10 independent operations.
- "Other backends don't have it" needs to be distinguished: not verified in this framework, not implemented in this repository, or truly not implemented in the pinned version of the target library. Sample selection follows the user's intent first; give evidence after checking the pinned repository, version and operation contract, and do not claim that it does not exist anywhere in the ecosystem.
- Having no counterpart in all three backends is the preferred condition; whether 5 suitable samples exist is still to be investigated. Do not quietly substitute a different tile name, a variant of the same operation, or a sample that already has a proof. If there are not enough, report the shortfall and the weaker conditions that are available first.
- The initial interface can be brought up and calibrated with one known operation, but it is not mixed into the count of the 5 new operations. New samples balance provability and different difficulties, and avoid being all element-wise wrappers around a single instruction.
- After fixing the common semantic base, record the added intrinsics, contracts, lemmas, front-end changes and incremental cost. When the target has no native implementation to compare with, performance can be compared against a scalar or auto-vectorized reference on the same target, with the baseline identity and compiler flags stated.
- "From mature to immature" suits a description of a specific target's software gap; it should not label all of HVX as immature. A safer shared wording is "use a mature source implementation to fill in functionality for the target backend, and verify the new implementation".

**User decision (2026-11-04): accept the relaxed selection condition.** The basis is the [feasibility survey](feasibility-e2-e3-e4-20261104/REPORT.zh-CN.md): in the pinned XNNPACK `867d5a34`, the only family that meets "no implementation in any of NEON, RVV and HVX" and is wired into an operator is qs8-vprelu, which is fewer than 5. So E2's main condition becomes "NEON has it, and neither RVV nor HVX has a native kernel (the config falls back to scalar)"; qs8-vprelu, which meets the original strict condition, is marked separately.

- The candidate shortlist is the survey's suggestion and is **not frozen yet**: qs8-vprelu, f32-vsigmoid, f32-velu, f32-ibilinear, x8-lut, with f32-raddextexp as a backup (not wired into an operator, which must be noted).
- The paper states truthfully that the selection condition is a software gap relative to the pinned commit, and reports for each operation which tier of the condition it meets.
- The original sentence "having no counterpart in all three backends is the preferred condition" is kept as historical wording; this decision takes precedence.

## E3: cross-checking XNNPACK's independent implementations

- Pair by the same operation semantics and calling contract, not only by function name. Pin the source and profile, and check the original implementations first, rather than first changing them into versions that are easier to prove equivalent.
- An unfinished proof does not mean non-equivalence; only an exact counterexample counts as a difference. Non-equivalence does not automatically mean a bug either: it may be a legitimate difference in numerical strategy, a different input domain, a front-end or model error, or a real implementation error.
- Minimize the counterexample first, check that the input and memory are legal, then reproduce it on the original code. Use the available target hardware, or a trusted simulator with its limits stated, and record the tools and configuration. Counterexamples in the model and reproductions on the original program are labelled separately.
- For counterexamples that are infeasible under the original setting, complete the preconditions according to the policy and review them. Only a contract violation on real, legal input counts as an upstream bug candidate. Known historical problems, repeated root causes and new findings are counted separately.
- A PR draft contains a minimal reproducer, the basis for correctness, a minimal patch, a regression test and, where needed, a performance comparison. Only preparing drafts is authorized here; no message is sent to maintainers and no PR is published automatically. If a patch has not been accepted, do not write "fixed upstream".
- If in the end no new bug is found, we can still report proof coverage, legitimate differences and contract clarifications. "We must find some bugs" cannot be set as the success condition.

**User decision (2026-11-05):** E3 is positioned as "equivalence verification of the multiple independent implementations inside XNNPACK; bugs are found along the way during verification". There must be positive controls whose proofs go through completely. Our own bug-finding means (the survey of main-loop and tail consistency, bounded SMT falsification, and so on) are only auxiliary, and every bug must state how it was found. About 10 pairs are selected, all from the 38 pairs listed by the feasibility survey; see [PLAN-20261105.zh-CN.md](PLAN-20261105.zh-CN.md).

## E4: one complete small program

- Prefer a real call chain over an artificially assembled demo. Candidates are image preprocessing or a complete Softmax; the concrete object is still to be chosen. Softmax is harder numerically and in its reductions.
- The verification boundary should include the scalar glue code, loops, lengths and strides, buffers and the necessary parameter initialization, and state clearly which parts of the runtime, allocation and scheduling are outside. Proving only the called kernels does not count as verifying the complete program.
- The postcondition of one stage must satisfy the precondition of the next. A relaxed per-kernel output relation is not necessarily composable, especially for signed zeros, NaN payloads, rounding and approximate algorithms. Either keep the intermediate semantics, or prove that the consumer does not distinguish the relevant differences.
- Measure the performance of the whole pipeline on the same target platform, and record the cost of migration, of reusing shared assets and of the new composition proofs. A speedup of a single kernel is not an end-to-end speedup.
- If it is not finished, report the boundary actually proved and the gaps; do not use "calls several proved kernels" in place of program equivalence. E4 is the ideal goal described by the user and cannot be written up in advance as an existing contribution.

## Three case studies (suggestion; choose from actual results, do not preset how the story ends)

| Case | Question to answer | Evidence that must be included |
| --- | --- | --- |
| C1 Verification that keeps the optimized code | Can we avoid destroying the optimized structure for the sake of the proof? Which proof assets are reusable? | Diff between original and final version, the difficulties, how they were solved, whole-kernel acceptance, performance and cost before and after |
| C2 Infeasible counterexamples and contract completion | How do we judge that a counterexample does not belong to the original application setting, without arbitrarily shrinking the domain? | Minimal counterexample, basis in the caller or parameter generation, old and new spec, review of legal-domain coverage and necessity, re-verification |
| C3 Diagnosing and fixing a real difference | How does cross-checking get from a difference to a reproducible, reviewable problem? | Reproduction on the original program, legality and root cause, the necessary fix or a statement of numerical policy, regression and a PR draft (if applicable) |

If there is no qualifying new problem for C3, use a problem actually met in application composition as the third case; do not manufacture a bug. The application itself is reported in full under E4. The case studies explain mechanisms and lessons; they do not repeat the numbers of the main table and are not evidence of overall coverage.

## Result analysis (suggestion; shares the ledger with the core experiments)

1. **Coverage and failure types:** stratify by family, memory structure, numerical semantics and ISA; make unknowns, tool problems and counterexamples explicit, and do not list only the number of successes.
2. **Cost breakdown:** time, tokens, peak memory, failed retries, the first-time cost of shared foundations and the later increments; separate agent round trips from verifier time. Speedup opportunities cannot be inferred from total time alone.
3. **Effect of reuse:** first report the real dependency reuse. To claim "lower cost", pick a few matched tasks for a controlled comparison with and without existing assets, controlling model, budget, tools and task difficulty; when that cannot be controlled, report descriptive results only.
4. **Modifications and performance:** analyse as-is, adapted and legitimately fixed versions separately; same platform and configuration, and keep the raw timing samples of the optimized and the fixed versions. Line counts support the review but do not replace the semantic impact.
5. **Audit of contracts and counterexamples:** tally the reasons for revisions, the basis for legal-domain coverage, the categories of real differences and the status of upstream feedback. Non-vacuity checks and targeted negative controls help find spurious passes, but they do not replace a proof that the full semantic model is correct.

What reviewers will most need answered: is the verified code really the optimized version (E1 identity and performance); are the 5 new operations just easy samples (E2 selection and coverage); was the domain shrunk to buy success (contract audit and C2); are the "bugs found" actually legitimate differences (E3 reproduction on the original program); does the small program really compose (E4 call boundary).

## Suggested paper organization

The introduction raises the replaceability question. One case shows the real challenge. The method covers intrinsic semantics, shared contracts, spec/impl/proof and the review boundary. The evaluation uses E1–E4 to answer four questions: optimization, extension, cross-checking and composition. The analysis and the three cases explain the results. The limitations state the sources, the numerical policy, the fixed hardware parameters, model trust and unfinished items. The final abstract and contributions list only what was actually completed and has evidence.

The planning uses the claim–evidence check of paper-outline and is saved as local Markdown; this round ran no dedicated outline validator and no new experiment.
