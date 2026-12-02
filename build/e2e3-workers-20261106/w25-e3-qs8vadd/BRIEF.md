# W25：E3-26 qs8-vadd-minmax NEON ↔ AVX2

开始前读 `E3-COMMON.zh-CN.md`、`PROOF-GUIDE.zh-CN.md` 和 COMMON-RULES 里的 B1 条款（交包前必须跑 scan_goal 扫描）。

## 配对
- A = `src/qs8-vadd/gen/qs8-vadd-minmax-neon-ld64-u32.c`，注册在 `binary-elementwise-config.c:1263`。
- B = `src/qs8-vadd/gen/qs8-vadd-minmax-avx2-mul32-ld64-u16.c`，注册在 `:1283`。
- HVX 版 `qs8-vadd-minmax-hvx-u128.c`（`:1336`）这次不做。
- 参数都由 `xnn_init_qs8_add_minmax_scalar_params` 初始化。

要先核对的分歧点：
- 定点乘数；
- 舍入右移（NEON `vrshl` 对 AVX2 的 srai 加舍入）；
- 饱和与钳位的先后顺序；
- 尾部（OOB 读）；
- 参数值域：取 init 函数实际能产生的范围，即 scale 比和 zero point 的范围（参照 C-007 的做法）。

## 背景
- 数据是整数，不涉及 NaN 问题。
- 同一个 op 的 NEON↔RVV 版本以前做过（框架期，RVV 一侧修过），可以参考 `research/project-plan-20261102/` 里的 E1 记录，以及 `kernel-progress.csv` 里相关条目指向的证明包。

## 任务
1. **差分。** 对所有能落进 init 输出范围的参数组合（覆盖 a/b 的 scale、zero point、output min/max），配合全部 int8 输入对（65536 种）和不同的批长、尾部，比较两边输出。
   - 若不等价：按 L1–L3 处理，主结果保留。
   - 条件只能以 XNNPACK init 函数或契约为依据，标 `[VEKTO-C-候选]`。
2. **证明。**
   - x86 一侧用仓库当前的规则工具（v1.11）。
   - NEON 一侧等 v1.12（NEON X-C）出来后用工具输出生成；在此之前先做 x86 单元、lane 层和桥。
   - 遇到工具缺口时等工具，不手改源码。
3. **交付。** 标准同 E3-COMMON。包要自足，不引用包外路径。
