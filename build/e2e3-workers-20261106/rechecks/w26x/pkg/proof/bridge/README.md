# proof/bridge — the two sides' contracts, the function specification, the comparator

* `contracts.json` — whitespace-normalised signature + contract of
  `xnn_x32_transposec_ukernel__4x4_aarch64_neon_tbl128` and `xnn_x32_transposec_ukernel__4x4_sse` **as they are proved in their own
  kernel units** (annotation of the rule-tool output by `proof/gen/gen_neon.py` / `gen_sse.py`), and of `spec.c::equivalent`.
  The two kernel contracts are identical except for the function name; both say
  `Require` = input domain (C-022, C-024, XNNPACK's two asserts as `xt_strideok`, arrays at ghost addresses) and
  `Ensure UCharArray::full(PO, nout, xt_result(IN, OLD, BW, BH, IS, OS))` — the one function `XtLib.XtBase.xt_result`
  (`xt_part` after the last column group) is the whole functional specification of both kernels.
* The equivalence unit `equiv.c` (generated per run by `proof/gen/gen_equiv.py`) declares both kernels with exactly these contracts
  (no body) and contains `spec.c::equivalent` verbatim.  `proof/lib/units.py::check_contracts` compares, per run, name, signature and
  contract text (whitespace-normalised, nothing else) of the proved definition, of the declaration in `equiv.c`, and of
  `contracts.json`.
* The comparator (observation relation) is `spec/observation.v` (`outputs_related`); `XtLib.XtResult.xt_result_related` proves that the
  two final buffers are related whatever the initial contents of the two output buffers were; it is used by the return witness of
  `equivalent` (`proof/gen/gen_equiv_manual.py`).
* The shared intrinsic contract libraries are `contracts/neon/neon_xc.h` and `contracts/x86/sse_xc.h` (named Coq functions in
  `XtLib.XtNeon` / `XtLib.XtSse`; no C bodies); faithfulness evidence = the differential tests that `check.py` reruns
  (`difftest_contracts/`).
