# W26：E3-35 x32-transposec NEON ↔ SSE（可选 AVX）

开始前读 `E3-COMMON.zh-CN.md`、`PROOF-GUIDE.zh-CN.md`，以及 COMMON-RULES 里的 B1 条款（交包前做 scan_goal 扫描）。

## 配对
- A = `src/x32-transposec/x32-transposec-4x4-aarch64-neon-tbl128.c`，注册在 `transpose-config.c:79`。
- B = `src/x32-transposec/x32-transposec-4x4-sse.c`，注册在 `:106`。
- 余力：`gen/x32-transposec-8x8-reuse-multi-avx.c`，注册在 `:123`。

这是纯数据搬运，没有参数，预期两边完全相等。要先核对的分歧点：
- 边缘 tile（block_width/height 不是 4 的倍数）；
- 输入/输出 stride 与别名假设（是否允许重叠，以 XNNPACK 的调用路径为准）；
- OOB 读。

## 背景
同一 op 的 NEON↔RVV 版本在框架期做过，可以参考 `research/project-plan-20261102/kernel-progress.csv` 和 E1 记录里的对应包。

## 任务
1. **差分。** 覆盖 block_width/height 在 1..33 的全部组合，以及若干种 stride（含不对齐）和元素取值。不等价时按 L1–L3 处理。条件只能以 XNNPACK 自己的调用契约为依据，并标 `[VEKTO-C-候选]`。
2. **证明。**
   - x86 一侧用仓库当前的规则工具（v1.11）。
   - NEON 一侧等 v1.12（NEON X-C）出来后，用工具输出生成；在那之前先做 SSE 单元、lane 层和桥。
   - 遇到工具缺口时等工具，不要手改源码。
3. **交付。** 标准同 E3-COMMON；包要自足。
