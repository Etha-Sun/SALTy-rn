# W16：E3-25 qs8-f32-vcvt NEON ↔ AVX2

见 `E3-COMMON.zh-CN.md`。
- A：`src/qs8-f32-vcvt/gen/qs8-f32-vcvt-neon-u32.c`（`unary-elementwise-config.c:2856`）
- B：`src/qs8-f32-vcvt/gen/qs8-f32-vcvt-avx2-u16.c`（`:2872`）
- params：`struct xnn_qs8_f32_cvt_params` / `xnn_init_qs8_f32_cvt_scalar_params`（zero point 的范围按 E1 的 C-007：init 收 int8_t）。
- 计算是 `(x - zp) * scale`；int→float 精确，关键看两侧是 FMA 还是 mul+add、scale 的舍入是否一致。
- 输入只有 256 个 int8 值：对每个 (zp, scale 的代表值) 做穷举差分；scale 用随机 + 边界（次正规、极大、Inf、NaN）。
- E1 做过 NEON ↔ RVV 的 qs8-f32-vcvt（旧包在 vegeta 上，现在不可用），这里从头做。
