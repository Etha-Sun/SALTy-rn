# MSG-47 → c03 GEMM：MSG-46 原生目标的整核重新证明（监督者 2026-11-29）

## 现状
MSG-46 候选的三路完整生成已由监督者跑完，**全部成功**：

| VLEN | qcp_rc | 墙钟 | 峰值 | 字段数 | 原生目标目录 |
|---|---|---|---|---|---|
| 128 | 0 | 3540 秒 | 27.5 GiB | 2515 | `runs/msg46-supervisor128-full01/generation/` |
| 256 | 0 | 2957 秒 | 27 GiB | 2515 | `runs/msg46-supervisor256-full01/generation/` |
| 512 | 0 | 2998 秒 | 27 GiB | 2515 | `runs/msg46-supervisor512-full01/generation/` |

- 各 VLEN 的 unit、raw goal 的 sha 和资源记录，都在对应目录的 `status.json` 里。
- `runs/msg46-supervisor{128,256,512}-review01/` 是 prepare 阶段的预检产物。

**用户已经确认：** Codex 额度只要剩余 ≥30%，就可以继续。

## 本轮任务：把 MSG-46 的整核目标证到可以过门禁
1. **冻结输入。** 先把三份 raw goal 和 status.json 复制或冻结到你自己的 run 目录，记下 sha。
   - 监督者的 run 目录不要改动。
   - 这三份 raw goal 在 ledger 里是唯一的上游输入。
2. **导入与运输。** 完成 History.v 编译、C03Msg46 映射、native transport 和 support 的重建。
   - 旧的 2825 个字段的 credit **不能直接转移**，这一点在 MSG-45 已经说明。
   - 旧 tactic 可以拿来当参考，也可以复用。
3. **重新证明。**
   - 先做 VLEN 128，按字段类别批量处理：partial_solve、which_implies、safety、entail、return。
   - 128 闭合以后，把同一套证明搬到 256 和 512 上，差异逐个处理。
   - 同一个 VC 连续失败 3 次，就换思路。
4. **独立审计。** 对每个 VLEN 做三项检查：Print Assumptions 对照 STANDARD allowlist；B1 扫描；禁用公理 `addr_of_arrow_field_inv` 不得出现。
5. **组装包并跑门禁。** 按 IGEMM（MSG-35）的包结构和门禁，组装 GEMM 包。
   - 工具和库都要 vendor 进包，并钉住 sha。
   - 包要可搬移，不能写死绝对路径。
   - 先分阶段用 `--jobs 8` 跑通。
   - 最后的完整门禁（`--jobs 32`）和搬移复跑，如果预计超过 2 小时，就写好命令交给监督者。

## 约束（不变）
- 资源上限：coqc 每个 ≤32 GiB；需要 QCP 时每个 ≤64 GiB。不依赖 `/usr/bin/time`。
- C token、函数合同、intrinsic 合同、spec 都**不得改动**。不得新增公理，不得弱化。
- 原版结论不变：NaN 位不等价，在 C-017b/C-018 条件下等价。这个结论仍是主结果。
- 发现需要改注解或改 C 时，写清楚理由后停下，不要自己重新生成整核。

## 交付
- 在 `work/REPORT.md` 里新开一节 `## MSG-47`，写明：
  - 每个 VLEN 已证的字段数和总字段数；
  - 审计结果；
  - 包的路径；
  - 交给监督者的命令。
- 进度要写进 `dev/msg47/STATE.md`，方便中途被额度打断后接着做。不要留后台任务。
