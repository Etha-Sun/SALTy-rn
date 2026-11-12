# XNN-005（候选）：f32-vexp rational-3-2 的指数钳位在 x86/scalar 上把 NaN 变成有限值，exp(NaN) 返回 +0.0

> 监督者收录（2026-11-08）。发现者：E3-03 worker W19（`build/e2e3-workers-20261106/w19-e3-vexp/`）。状态：**候选**，NaN 契约判断未定，见"判断"。未对外报告。

## 事实
- XNNPACK `867d5a34`，模板 `src/f32-vexp/rational-3-2.c.in:80/134/174`：`vz_prime = xnn_min_f32(xnn_max_f32(vz_prime, vm127), v128);`，变量放在第一个操作数。
- 各 ISA 的 `xnn_max_f32` 遇到 NaN 的行为：
  - NEON `vmaxq_f32` 传播 NaN，wasmsimd `wasm_f32x4_max` 也传播 NaN。
  - x86 `_mm*_max_ps` 遇到 NaN 返回第二个操作数，即 vm127。
  - scalar `a > b ? a : b` 遇到 NaN 返回 b，同样是 vm127（`src/xnnpack/simd/f32-scalar.h:75`）。
  - HVX `Q6_Vsf_vmax_VsfVsf` 尚未核实。
- 结果：FMA3 kernel 对输入 `0x7fc00000` 返回 +0.0，NEON kernel 返回 NaN。W19 做了 C 级 2^32 穷举（按块哈希比较），差异全部落在 NaN 输入上；Coq 里有 lane 级定理 `exp_lane_nan_counterexample`。
- 修复变体：`w19-e3-vexp/work/variants/b_fixed.patch` 交换了操作数顺序，2^32 输入下与 NEON 逐位相同。性能未测。

## 判断（未定）
- **L1**：exp 算子不限制输入，NaN 是 XNNPACK 能接受的输入。
- **L2**：测试的参考实现是 `std::exp`，NaN 进 NaN 出。`test/vunary-microkernel-tester.h:122` 写明，参考值为 NaN 时要求输出也是 NaN。但 Exp 的测试输入只取 `[-10,10]`（`test/unary-ops.h:570`），NaN 从没被测过。
- **反方证据**：XNNPACK 自己的 scalar 实现同样返回 0，所以也可以理解为 NaN 不在 XNNPACK 实际承诺的范围内。
- **监督者处理**：
  - 主结果保留为"原版 A≠B，带反例"。
  - 条件结果采用不缩小输入域的写法"A ≡ B_fixed"，**不采用**"输入无 NaN"这个条件。
  - 是否把它算作 XNNPACK bug，留到兄弟排查（W23）完成后，交用户决定（见 PENDING-USER）。

## 兄弟排查
W23：`build/e2e3-workers-20261106/w23-nan-clamp-siblings/`。

---

## 补充（2026-11-08，W23 兄弟排查；`build/e2e3-workers-20261106/w23-nan-clamp-siblings/work/REPORT.md` §3、§5.1、§6）
- **vexp 全部注册变体**：sse2、sse2fma、avx、fma3、avx512f（div）和 scalar 回退都把 NaN 变成 +0.0；NEON 和 wasmsimd 传播 NaN；HVX 未能实测（QEMU 不能执行 HVX 浮点）。所以同一个 `xnn_f32_vexp` 算子对 NaN，在 x86 上输出 0，在 ARM64 上输出 NaN。
- **同机制的一元兄弟**：只有 velu 的 wasm-x86/relaxed 风格。它的 `pmax` 语义与 x86 相反，符号位为 1 的 NaN 会变成 -1.0。其余超越函数（vtanh、vsigmoid、vgelu、vsin/vcos 等）实测都传播 NaN。vtanh 不受影响，是因为它把常量放在第一个操作数。
- **修复**：W19 的换位写法在 x86-gcc、x86-clang 和 aarch64 上让全部 vexp 变体传播 NaN；对全部非 NaN 输入，输出逐比特不变（x86 穷举全部 2^32 个非 NaN 比特模式）。
- **NaN 契约（§6）**：XNNPACK 没有书面的 NaN 契约。
  - 随机测试会把 NaN 冲成 0（`buffer.h:973-979`），各算子的 Domain 也排除 NaN。测试器 :122 的 NaN 断言因此对 NaN 输入从不生效。
  - 只有 vtanh 和 vrsqrt 在 `special_values` 里断言了 NaN→NaN。
  - 算子层不过滤 NaN 数据，只拒绝以 NaN 作钳位范围。
  - `vbinary-microkernel-tester.cc` 里有注释 "not all our kernels do this"。
- **监督者更正**：上文"判断"一节引用测试器 :122 作为 NaN 契约的证据，这条证据比原先估计的弱，因为对 NaN 输入那条断言根本不会执行。是否算 XNNPACK bug，统一交用户决定，见 PENDING-USER 的 P-NaN。

> **用户 2026-11-09：** 与 XNN-005 到 008 合并计为一类错误（NaN 行为跨 ISA 不一致）。有简单修复的就修复；没有的在 C-017 下证明。
