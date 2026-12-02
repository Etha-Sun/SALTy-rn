# W19：E3-03 f32-vexp NEON ↔ FMA3（rational-3-2-div）

开始前读 `E3-COMMON.zh-CN.md` 和 `PROOF-GUIDE.zh-CN.md`。

## 配对
- A：`src/f32-vexp/gen/f32-vexp-neon-rational-3-2-div.c` 里的 `xnn_f32_vexp_ukernel__neon_rational_3_2_div_u16`，注册在 `unary-elementwise-config.c:1352/1359`。
- B：`src/f32-vexp/gen/f32-vexp-fma3-rational-3-2-div.c` 里的 `xnn_f32_vexp_ukernel__fma3_rational_3_2_div_u32`，注册在 `:1373`。
- 两边来自同一个 rational 模板。要先核对的分歧点：NEON 和 FMA3 在哪一步用了 fma、哪一步是分开的 mul+add（逐行对照）；除法；`exp` 的范围钳位；指数位拼接；NaN、±Inf、上溢和下溢；尾部处理（NEON 是 tail load 还是 OOB 读，FMA3 用 maskload）。
- 主机 CPU 原生支持 AVX512F 和 FMA3。NEON 用 qemu-aarch64 运行。

## 任务
1. **契约核对与差分。** 先对全部 2^32 个 binary32 输入做逐位差分（参照 W13 vtanh 的做法：`w13-e3-vtanh/work/`），再测整块调用、随机长度和尾部。
   - 如果不相等，按 L1–L3 定位反例：最小输入，以及发生分歧的那条指令。原版"不等价"作为主结果保留。
   - 只有当 XNNPACK 自己的契约给出依据时，才能加条件；所有条件标 `[VEKTO-C-候选]`。
2. **证明。**
   - **复用 W13 的东西。** W13 是同一 rational 家族的 vtanh：lane 库、迭代引理、NEON/FMA3 合同，以及 x86 用 X-C 出参形式的经验。
   - **x86 一侧**用仓库当前的规则工具（v1.10 起，X-C）。
   - **NEON 一侧注意 QCP 缺陷 B1。** 被调函数有按值结构体形参、调用处带 `/*@ where v=&x */` 时，被调函数 Require 的原子在调用后不被消耗，VC 左端会自相矛盾（见 `w13-e3-vtanh/work/blockers/neon-byvalue-store/`）。这种矛盾前提下证出的 VC 不算数。NEON 的 X-C 已批准，由 W05 实现。工具发布之前，可以先做差分、x86 一侧和 lane 层；NEON 单元等工具出来后，用工具输出生成。
3. 交付标准同 E3-COMMON：`proof/check.py` 在空目录下 rc=0，门禁齐全，`ledger.json` 记录所有 sha256。如果做不到，`REPORT.md` 要写清楚停在哪里、为什么停。
