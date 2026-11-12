# XNN-007（候选）：x86 和 scalar 版的 f32 rmax/rmin/rminmax 静默丢弃 NaN

> 监督者收录（2026-11-08）。发现者：W23（`build/e2e3-workers-20261106/w23-nan-clamp-siblings/work/REPORT.md` §5.2）。E3-09（W14，NEON↔RVV）和 E3-10（W21，NEON↔AVX）的反例属于同一现象。状态：**候选**，判断交用户（PENDING-USER P-NaN）。未对外报告。

- **机制**：累加器写在第一个操作数，即 `vmax = max(vmax, vt)`。在 x86 上 `vt` 为 NaN 时返回第二个操作数；`vmax` 为 NaN 时则返回 `vt`。所以结果里的 NaN 依赖它所在的位置。
- **覆盖**：441 种（批长，位置）组合中，avx、avx512f、scalar 只在 17 种里保留了 NaN，sse 只在 14 种里保留；aarch64 的 NEON 版 441/441 全部保留 NaN。
- **注册行**：`reduce-config.c` 922、927、932、936（rmax），rmin 和 rminmax 同样。
- **修复**：没有简单的换位修复，建议报告给维护者，而不是自己写补丁。
- **旁证**：jax-ml/jax#41335 的二手摘要说 XNNPACK 归约不传播 NaN，原文未读到。

> **用户 2026-11-09：** 与 XNN-005 到 008 合并计为一类错误（NaN 行为跨 ISA 不一致）。有简单修复的就修复；没有的在 C-017 下证明。
