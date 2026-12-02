# W29：E3-08 f32-vclamp NEON ↔ AVX

开始前先读这几份：`E3-COMMON.zh-CN.md`、`PROOF-GUIDE.zh-CN.md`，以及 COMMON-RULES 里的 B1 条款和"NEON 单元的生成方式"一节。另外有两条用户已经决定的规则：P-NaN（XNN-005 族，条件 C-017）和 C-018（不覆盖原地调用），见 `research/project-plan-20261102/CONDITIONS.zh-CN.md`。

## 配对
- A = `src/f32-vclamp/gen/f32-vclamp-neon.c`，注册在 `unary-elementwise-config.c:960`。
- B = `src/f32-vclamp/gen/f32-vclamp-avx.c`，注册在 `:976`。
- HVX 不做。
- 两边都来自模板 `simd.c.in`。

要先核对的分歧点：
- NaN 经过 min/max 时的行为，操作数谁在前（参照 W23 的报告）；
- 边界上 ±0 的处理；
- `lo > hi` 时的结果（参照 XNN-001 的 s8 情形）；
- 尾部处理和 OOB 读。

注意：E3-34（s8/u8-vclamp）由 W12 负责，与你无关，不要碰。

## 任务
1. **差分。** 单 lane 对 x 做 2^32 穷举，配上若干组 (lo, hi)，包括 ±0、±Inf、NaN 和 lo>hi；再做整核的各种长度。不等价时按 L1–L3 处理；NaN 相关的差异按 P-NaN 的决定处理。
2. **证明。** NEON 一侧用 `--preprocessed` 加 neon-xc 配置；x86 一侧用仓库当前的工具。遇到工具缺口就停下来报告，不要手改源码。
3. **交付。** 标准同 E3-COMMON：包要自足，树哈希不含构建产物，交包前做 B1 扫描。
