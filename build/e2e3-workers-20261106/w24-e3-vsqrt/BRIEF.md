# W24：E3-18 f32-vsqrt NEON ↔ AVX（consistent 路径 sqrt，以及 default 路径 rsqrt 作对照）

先读 `E3-COMMON.zh-CN.md` 和 `PROOF-GUIDE.zh-CN.md`。COMMON-RULES 新增了 B1 条款，交包前必须做 scan_goal 扫描。

## 配对
- **A**：`src/f32-vsqrt/gen/f32-vsqrt-aarch64-neon-sqrt.c`，注册在 `unary-elementwise-config.c:2077`。
- **B1**（主证明对象）：`src/f32-vsqrt/gen/f32-vsqrt-avx-sqrt.c`，consistent 路径，注册在 `:2107`。预期与 A 相等，因为两边都是 IEEE 正确舍入的 sqrt。
- **B2**（只做对照，不做证明）：`f32-vsqrt-avx-rsqrt.c`，default 路径，注册在 `:2092`。它用 rsqrt 加 Newton 迭代，是近似计算。
- 先核对的分歧点：尾部处理（OOB 读，或 maskload）；对 -0、负数、NaN 载荷、+Inf、次正规数的处理。

## 任务
1. **A ↔ B1：差分。** 单 lane 做 2^32 穷举（参照 W13 的做法），整核测各种长度和尾部。
2. **A ↔ B1：证明。**
   - x86 一侧用仓库当前的工具（v1.11）。
   - NEON 一侧要等 v1.12（NEON X-C）；在此之前先做 x86 单元、lane 层和桥接。
   - 交付标准同 E3-COMMON。
   - 如果遇到工具缺口，等工具支持；不要手改源码。
3. **A ↔ B2：对照。**
   - 测 2^32 输入下的 ulp 误差分布和特殊值行为。
   - 判断 XNNPACK 的测试容差是否覆盖这些误差（看 `test/unary-ops.h` 里 SquareRoot 的 Tolerance 和 Domain）。
   - 写成"合法近似"还是"超出容差"的结论，附证据。
   - 不做 QCP 证明。
