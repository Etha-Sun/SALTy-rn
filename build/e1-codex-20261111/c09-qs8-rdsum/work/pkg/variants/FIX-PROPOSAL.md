# c09 FIX-PROPOSAL：A 行计数补丁已否决（历史提案）

## 监督者最终裁定（11-12）

HANDOFF-c09.md 明确不批准 `A_fixed-rows.patch`。冻结 A 与 XNNPACK 参考源码一致，C-005 域内不存在所提计数截断。正式目标改回原版 A 与原版 Bopt 在 C-005 下的条件等价；此补丁及已有变体证明仅保留为历史记录，不再推进。裁定原文保存在 work/evidence/HANDOFF-c09-supervisor-ruling.md。

统一库维护者负责提供 floor 的有界整数 fp64 输入合同；本包不得自行补合同。下文是裁定前的提案，不构成仍待批准的申请。

## 状态与建议

状态：未批准。依据最新 E1-COMMON「修复变体必须先经监督者批准」及「A（NEON 参考）尽量不改」，暂停使用现有 A_fixed 补丁推进证明。此前的变体测试、符号执行和部分证明仅作历史证据，不作为已批准结果。没有找到 c09 的批准记录。

建议优先保留冻结 A，以已批准 C-005（rows<=2^24 及逐通道累加范围）做条件等价；原版 floor 仍需统一外部语义，见 REQUEST-INTRINSIC-v16.md。现有补丁不能仅以方便消去 floor 为理由获准：C-005 域内不存在这两处 int 行计数的截断问题。

## 精确补丁与规模

补丁：pkg/variants/A_fixed-rows.patch；变体：pkg/variants/qs8-rdsum.A-fixed-rows.c。

| 冻结 A 位置 | 改动 | 目的及范围 |
| --- | --- | --- |
| pkg/impl/qs8-rdsum.A-neon.c:39 | int r = rows → size_t r = rows | 保留 size_t 行数，避免大于 INT_MAX 时的目标相关有符号转换 |
| pkg/impl/qs8-rdsum.A-neon.c:127 | int num_batches = floor((rows+251)/252) → size_t num_batches = rows/252+(rows%252!=0) | 商余表达 ceil，避免加251回绕；变更计数类型并去掉浮点调用 |
| pkg/impl/qs8-rdsum.A-neon.c:128 | int r = rows → size_t r = rows | 与主通道路径相同的计数修复 |

逻辑改动点：2 类（剩余行数类型、批次数表达式及类型）；出现3处。替换3个 C 行（diff 中3删除、3新增），两个 hunk，无新增辅助函数。未改向量运算、累加次序、分组大小或优化；current_batch 保持 int，以保留末次减7后的负数退出。

## XNNPACK 依据及不能越过的证据边界

固定 XNNPACK commit：867d5a344790802ee067be62f572c2e2722bf6fb；以下路径均相对于配置仓库的 benchmark/XNNPACK。

- src/qs8-rdsum/gen/qs8-rdsum-7p7x-minmax-fp32-neon-u16.c:55、143–144 有相同的 int r / floor 代码。该文件整个函数体与冻结 A 相同（7884 字节，proof/l1/audit.py 检查）。**因此不能声称冻结 A 偏离了这份 XNNPACK 参考实现。** 现有补丁是否满足新规则「只修偏离 XNNPACK 参考语义的真实 bug」，尚缺依据，请监督者裁定；建议当前不批准。
- src/operators/reduce-nd.c:286–315 把 normalized_input_shape[4] 作为归约维；实际 shape normalization 保留 [2^31,16]，所审代码未给出 rows<=INT_MAX 的上界检查。
- src/operator-run.c:1480–1506 调用归约 kernel，并从上下文传递 rows/stride/output。没有执行完整默认 operator 来证明到冻结 u16 的可达性。
- src/configs/reduce-config.c:463–464、482–483 默认 AArch64 dispatch 是 neon_u32，并非冻结的 neon_u16，不能据此宣称默认 operator bug。
- 普通有效布局直接 kernel 调用 rows=2^31、channels=16、stride=16，首行1其余0、Init=0，原 A=0、Bopt=1，数学和1。证据 scratch/difftest-layout-01/status.json。它是冻结两函数直接调用的不等价证据，在 C-005 域外。

所提补丁解决该直接调用差异的计数原因；但并未证明超出 C-005 的整核结果，也未证明默认 XNNPACK operator 有此 bug。不能以该测试代替源语义依据或批准。

## 身份与已有验证

- 原版 SHA256：63798158b69457fe965a29a3b3371fa3dd7785c13182b75aa4b9c09704dd4d20
- 补丁 SHA256：74359447dfa8b6007801ffcc4226c868f9bef865815a79ed8149526a72460f1f
- 变体 SHA256：89f5315fda8d81a042282a6311ca7042252b61681669dcb25d560c945da92369

既有补丁 fuzz=0、普通差分及大行数回归通过，完整 A_fixed 门禁未通过。批准前不再推进变体证明。所有可提交 C/头文件/补丁必须仅含英文；说明文档保留中文。

## 需要监督者处理

优先请统一库/规则工具闭合原版 floor 的有界整数输入语义，允许回到未修改 A 的 C-005 条件证明。若仍要采用现有补丁，请先明确其相对哪一份 XNNPACK 参考语义构成真实 bug 修复，并以含上述补丁身份的明确批准记录决定后续。此文不作为批准。
