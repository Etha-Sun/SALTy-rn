# XNN-006（候选）：f32-vlog 用整数位运算取指数，把 NaN 和 +Inf 都算成约 88.78

> 监督者收录（2026-11-08）。发现者：W23（`build/e2e3-workers-20261106/w23-nan-clamp-siblings/work/REPORT.md` §5.1）。状态：**候选**，判断交用户（PENDING-USER P-NaN）。未对外报告。

- **机制**：`rational-3-3.c.in` 里的 `xnn_signed_getexp_f32` 用整数位运算取指数。NaN 和 Inf 的指数域都是 255，被当成 128 处理。
- **结果**：sse2、sse2fma、avx2、fma3（div 和 nr）、scalar、neon、wasmsimd 对 NaN 输入都输出 `0x42b1903f`（≈128·ln2）；+Inf 的输出相同。avx512f（div、nr）传播 NaN。
- **注册行**：`unary-elementwise-config.c` 第 1423–1474 行，其中 1438 行的 avx512f 不受影响；hvx（1474）未测。
- **测试覆盖**：Log 的测试 Domain 是 `{epsilon, 1000}`，`special_values` 里没有 NaN 和 Inf 输入。
- **与 XNN-005 的区别**：XNN-005 是 x86 和 NEON 之间不一致，这条是多数 ISA 一致地输出错误的有限值。

> **用户 2026-11-09：** 与 XNN-005 到 008 合并计为一类错误（NaN 行为跨 ISA 不一致）。有简单修复的就修复；没有的在 C-017 下证明。
