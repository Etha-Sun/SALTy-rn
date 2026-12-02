# W23：XNN-005（候选）兄弟排查：钳位写法导致 NaN 变成有限值

## 背景
`research/bugs/xnnpack/XNN-005-f32-vexp-nan-clamp/README.zh-CN.md`：f32-vexp 模板 `rational-3-2.c.in` 的 `xnn_min_f32(xnn_max_f32(x, lo), hi)` 把变量放在第一个操作数。x86 的 `_mm*_max_ps`/`_mm*_min_ps` 和 scalar 的 `a > b ? a : b` 遇到 NaN 都返回第二个操作数，于是 exp(NaN) 变成 +0.0；NEON 和 wasm 则输出 NaN。发现者是 W19（`w19-e3-vexp/work/REPORT.md`、`variants/b_fixed.patch`）。

## 任务（不需要 QCP 证明，只做源码分析和可复现的反例）
1. **f32-vexp 全部变体**：scalar、sse2、sse2fma、avx、fma3、avx512f、hvx、wasmsimd、neon，每个都要回答 NaN 输入输出什么。x86 和 scalar 在本机跑；NEON 用 qemu-aarch64；HVX 用 qemu-hexagon，参照 W03 的环境（`w03-hvx-probe/work/`）；wasm 有条件就跑，没有就读源码并注明。每个变体都要写明它在 config 里是否会被选中，给出注册行号。
2. **其他模板里同类写法的排查**：在 `src/*/*.c.in` 和 `src/xnnpack/simd/*.h` 的调用点中，找出 NaN 经过 `xnn_max_f32`/`xnn_min_f32`（或对应 intrinsic）、而变量放在第一个操作数的地方，重点看超越函数的输入钳位：vtanh、vsigmoid、velu、vgelu、vlog、vsin/vcos 等。
   - 对每个命中点，用实测或读源码确认 NaN 是否真的变成了有限值，而不是后面又被 NaN 掩码之类的步骤还原。
   - 已知反例：W13 实测 vtanh 的 NEON 和 FMA3 在 2^32 输入上逐位相同（含 NaN），所以 vtanh 应该不受影响，请核实原因。
3. **XNNPACK 的 NaN 契约证据**：
   - `test/` 中每个 unary 算子的 Domain，以及 `IsInSupportedRange`；
   - `vunary-microkernel-tester.h` 对 NaN 的断言；
   - operator 层是否过滤 NaN；
   - 文档或 issue 里的 NaN 政策（可以上网查 XNNPACK 的 GitHub issue，只读，不发帖）。
   最后给出一个结论：XNNPACK 是否承诺 NaN 传播。如果有分算子的承诺，逐个列出。
4. **修复建议**：采用 W19 的换位写法，即 `xnn_min_f32(hi, xnn_max_f32(lo, x))`，并在 x86 和 scalar 上实测它让 NaN 得以传播。性能不测，也不对性能下任何结论。

## 输出
- `work/REPORT.md`：逐个文件或模板列表，列出是否受影响、证据、最小反例和注册行，然后写契约结论。
- 建议的 bug 记录更新只写在报告里，不要改 `research/bugs/`，由监督者合并。**不对外报告。**
