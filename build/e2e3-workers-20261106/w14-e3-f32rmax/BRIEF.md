# W14：E3-09 f32-rmax NEON ↔ RVV（E4 依赖）

见 `E3-COMMON.zh-CN.md`。
- A：`src/f32-rminmax/gen/f32-rmax-neon-u16-acc4.c`（`reduce-config.c:913`）
- B：`src/f32-rminmax/gen/f32-rmax-rvv-u8v.c`（`reduce-config.c:967`）
- params：`xnn_f32_default_params` / NULL；两侧都从 `output[0]` 读初始最大值（softmax 传 -INF）。
- 先查的分歧点：NaN（NEON `vmaxq`/`vmaxv` 传播 NaN；RVV `vfmax_tu` + `vfredmax` 忽略 NaN，`rvv-u8v.c:42-46`）；-0/+0 平局时取哪个；归约顺序（max 满足结合交换，非 NaN 下顺序无关，但 ±0 的选择可能依赖顺序）。
- 预期：NaN 上不同（原始反例为主结果，按 L1–L3 分析：XNNPACK softmax 路径是否可能传入 NaN、参考语义怎么定义），非 NaN 输入上等价；±0 若不同也要给出反例。条件下的证明（如"输入无 NaN"）按 L1 的结论写 `[VEKTO-C-候选]`。
- RVV 侧三个 VLEN。归约证明思路参考 W04（`w04-e3-s8rmax/work/`，整数 rmax NEON ≡ RVV，已批准）。
