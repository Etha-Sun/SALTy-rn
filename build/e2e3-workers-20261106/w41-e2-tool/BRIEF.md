# W41: rule tool maintainer for E2 (supervisor, 2026-11-13)

The repository rule tool is `/srv/home/yuechunsun/tools/lean/tools/rvv_ptr_lower/` (v1.21.0; README `README.zh-CN.md` with rule table R1–R53; tests `rule_tests.py`). It is read-only for you. Copy it to `work/rvv_ptr_lower/` and make the changes there. The supervisor reviews your diff and merges it as v1.22.0.

## Requests (read the originals, with their minimal repros)
- w33 T2: `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w33-e2-x32unpool/work/REQUEST-TOOL.md`. HVX vector load/store through `uint32_t*` (and `int*`, `float*`), mapped to element-typed library names.
- w35 T1/T2/T3: `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w35-e2-maxpool/work/REQUEST-TOOL.md`. Identity macro assignment `vacc = xnn_pre_store_impl(vacc);`; function-like macro aliases mistaken for vector out-parameter functions. T3 (alpha-renaming of shadowed locals) only if a minimal repro shows it is needed.
- w36: `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w36-e2-transposec/work/REQUEST-TOOL.md`. R29 rejects `*p = (T) f(g(x))`.
- **Not in scope:** w34 T1 (do-while → while(1)/break as a general rule for the QCP segfault). This is a QCP workaround, and whether to turn it into a tool rule is for the user to decide. Do not implement it.

## Rules
1. Every rule must preserve semantics. Write the argument in the README rule table entry and add positive and negative tests to `rule_tests.py`. Existing outputs for all previously approved packages must stay byte-identical. Check this by rerunning the tool on the inputs recorded in the approved packages (w01, w06–w10, and E1 c-packages that pin v1.21.0) and diffing.
2. A narrow rule is better than a broad one. If a request is better handled differently (e.g. by the library or by an existing rule), say so.
3. English only in code and comments. Use finite timeouts.

## Deliverable
The modified copy, a `work/REPORT.md` with one row per request (accepted/refused, rule id, tests, byte-identity check result), and `work/tool-v1.22.0.diff` against the repository version.
