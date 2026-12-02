# W12：E3-34 s8/u8-vclamp NEON ↔ AVX2

见 `E3-COMMON.zh-CN.md`。
- A：`src/s8-vclamp/s8-vclamp-neon-u64.c`（`unary-elementwise-config.c:3200`）；u8 同目录对应文件。
- B：`src/s8-vclamp/s8-vclamp-avx2-u128.c`（`unary-elementwise-config.c:3222`）；u8 对应文件。
- params：`struct xnn_s8_minmax_params` / `xnn_init_qs8_clamp_scalar_params`（u8 对应）。
- **已知线索 XNN-001**（`research/bugs/xnnpack/XNN-001-vclamp-tail-order/`）：NEON u64 与 AVX2 s8 的尾部都写成 `max(min(x,hi),lo)`，主循环是 `min(max(x,lo),hi)`；AVX2 u8 一致。`lo > hi` 时输出随位置变化，而两侧尾部边界不同（64 vs 128），预期 s8、u8 都有 A≠B 反例。按 L1：先查 XNNPACK 能否传入 `lo > hi`（E1 的结论见 XNN-001 README），保留原始反例为主结果；再在条件 `lo ≤ hi`（若 L1 支持）下证明等价，和/或证明 A_fixed ≡ B_fixed（修复版只改尾部顺序，放 `variants/`）。
- 先做 s8，再做 u8。
