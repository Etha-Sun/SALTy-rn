# 最新裁定：V-005 不批准

HANDOFF-c10.md（2026-11-12）明确不批准 V-005，保留冻结原版 A，在 C-005 下证明原版 A 与原版 Bopt。下文只作历史提案；不再申请批准或基于其推进正式证明。历史变体材料移至 work/history-rejected-V005。

# V-005：qu8-rdsum A 的 size_t 行计数修复

状态：提交监督者复核并钉住精确补丁。此前 MSG-03c 允许实现该语义修复；`research/project-plan-20261102/FIX-AUDIT-20261112.zh-CN.md:24` 将 c10 的 +3/−3 行修复判为合格。按最新 E1-COMMON 的先审批要求补齐本文件；不把该审计解释为对任何额外兼容 C 改写的批准。

原件：`pkg/impl/qu8-rdsum.A-neon.c`，SHA256 `513063b3667ea19323f67b1c8076e6aa34be3a475adaf7e22e9cd1c8701f6054`。
补丁：`pkg/variants/V-005.patch`，SHA256 `e67f3cc5ea6f713e065f105e8e8d6f42fc72b908d67ecbb50c90a6258db9fb8d`。
变体：`pkg/variants/qu8-rdsum.A-fixed.c`。逻辑改动 1 项（保留 size_t 行数与批次数），C 行 +3/−3；不增辅助函数，不改向量指令、不改求和顺序、不改外层 do-while。

| 冻结 A 位置 | 改动 | 理由 |
|---|---|---|
| 43 | `int r = rows` → `size_t r = rows` | 参数 rows 是 size_t。原转换在 LP64、rows=2^31 时使 r 为负，从而跳过主计算。 |
| 181 | `int num_batches = floor((rows + 251) / 252)` → `size_t num_batches = rows / 252 + (rows % 252 != 0)` | 用精确的无符号 ceil，不经过窄 int 或浮点；商加余数形式不发生 rows+251 回绕。 |
| 182 | `int r = rows` → `size_t r = rows` | 尾通道路径同样保留完整行数。 |

`current_batch` 仍为 int：其初值 min(r,252) 在 [1,252]，减 7 后最小 −6，signed 类型对循环结束判断有意义，因此不作无关改动。

XNNPACK 参考依据（仓库内 `benchmark/XNNPACK/`）：

- `test/rdsum.cc:94-106`：独立参考使用 size_t r 从 0 到 rows，逐通道累加；再加初始 output。u32 输出按无符号模 2^32 语义。
- `src/operators/reduce-nd.c:283-290,314-334`：归约维度保留为 size_t axis_dim，并放入 context.channels。
- `src/operator-run.c:1487-1500`：原样将 context.channels 作为 rows 传入 kernel，无 INT_MAX 截断/拆批。
- `src/configs/reduce-config.c:572-575`：ARM NEON 路径选择 neon_u32；冻结 A 与该 XNNPACK 生成函数体 10623 字节逐字相同。AArch64 默认是 neon_u16（582-584），报告分别说明，未混为同一默认实现。

这是偏离参考逐行归约语义的真实 bug（XNN-002），不是求和/FMA 顺序或 NaN 实现差异。原版不等价结论保留，不加 rows<2^31 条件来掩盖它。

已有证据：`runs/l1-v16/status.json`（原体相同、真实 normalization 对 [2^31,32] 不拆归约维）、`runs/counterexample-v16-01/status.json`（原 A 首列 0、Bopt 三 VLEN 首列 1）、`runs/fixed-v16-01/status.json`（修复原件/批准 lowering 普通 1560 组与大行数回归通过）。这些是差分/可达性证据，不是 NEON 整核等价性证明。

QCP 人工兼容改写候选将单独放在 `manual-rewrites/`，不在 V-005 中捆绑，未经用户签字不进入 pkg。
