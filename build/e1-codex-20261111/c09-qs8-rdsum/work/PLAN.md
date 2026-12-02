# c09：qs8-rdsum 复用评估与执行计划

本轮读完 `../BRIEF.md`、`../../E1-COMMON.zh-CN.md`（含全部追加条款）。遵循 BRIEF 的最新流程：计划后继续第二阶段，仅遇明列停止条件时停。本次在统一库覆盖核对发现缺 intrinsic，因此在第二阶段前置检查停下，详见 REQUEST-INTRINSIC.md。

## 对象与差异

- 分支实际为 `vekto`；只写本 work，未修改原始 impl、共享库、仓库规则工具，未提交。
- A：`impl/qs8-rdsum.A-neon.c`，来源 `keaganchern/SALTy-rn@be16280c7`。
- Bopt：`impl/qs8-rdsum.Bopt-rvv.c`，来源 `keaganchern/optimized-rvv-kernels@80feb4564`。
- 原 harness 是 RVV 对标量参考、固定 rows=10/channels=16，不能直接作为 A/Bopt 全域等价性证据。
- A 按通道 16/8/4/2/1 分支，7 行展开、252 行 int16 分批，用 zero 补末尾行；两处把 size_t rows 转为 int，尾部用 `floor((rows+251)/252)`。最后一个通道使用 C 有符号 `*output +=`。
- Bopt 使用 e8m2/e16m4/e32m8，240 行分批、16 行展开及逐行尾部，rows 始终 size_t，无 zero 补行，全部输出用向量加法。VLEN 128/256/512 的 VLMAX 分别为 32/64/128。
- 精确源哈希、库合同头哈希、库 SHA256SUMS 哈希、工具脚本哈希见 `evidence/intrinsic-coverage.json`。工具版本实际为 1.18.0，统一库采用 v1.5。

## 差异候选与条件

1. A 的 rows 转 int：rows=2^31 时通道主循环不做行累加，Bopt 继续处理。仅为代码分析候选，尚未在本轮执行，不能宣称已复现。旧包相同输入是 A/B0 两侧同错，不能搬作 A/Bopt 反例证据。
2. A 尾部的有符号加法：Init=INT32_MAX、rows=1、input=1 时存在 C UB；这不是定义良好的两输出反例。
3. 采用用户已定 C-005（`research/project-plan-20261102/CONDITIONS.zh-CN.md:47`，另见 DECISIONS-FOR-REVIEW 的两次修订）：每通道 rows<=2^24，Init−128*rows>=INT32_MIN，Init+127*rows<=INT32_MAX。该条件同时使 A 的 int rows 转换及 rows+251 安全；不得把它称作本轮新发现的 XNNPACK 必然调用条件。
4. 输入/输出分离按 [VEKTO-C-018]。输入行可读范围、zero 补行所需零字节范围及地址条件只作代码分析，写入合同。不做额外内存实验。
5. 如果补库后发现需新增 C-005 以外条件，必须先查 XNNPACK 调用链；有直接来源则标 [VEKTO-C-候选] 并继续，无来源则报告停止。不静默继承旧包的修复 A 或全 rows 域 spec。

## 可复用资产

- 旧包 `build/qcp-kernel-framework/verification/qcp/verified/qs8-rdsum/`：逐列数学结果、RDMap/rd_mem 只读内存描述、分批/行组/地址引理、标量与向量连接思路。`proof/coq/ProgressModel.v`、`VectorModel.v`、`SelectFacts.v` 等是候选；需逐依赖检查旧模型与新统一库的连接，未核对的文件不能直接计作已复用证明。
- 旧 `proof/repair*.patch`、`original-counterexamples.json`：仅作诊断参考；旧包修复过 A 和 B0，不是本轮 A/Bopt 证明。旧 intrinsic 合同不复用。
- W22 `w22-e3-f32qs8cvt/work/pkg-v3/proof/check.py`：复用门禁结构、完整命令/status/partial 处理、合同逐字比较与变异检查、差分重跑、调用闭包与见证；按 qs8-rdsum 重做对象绑定。
- 共享库 v1.5：必须直接引用或逐字钉住；目前覆盖不足，见补库请求。不能在包里补私有 intrinsic 合同。
- 预期可省掉重新设计数学规格、只读内存表示和门禁框架的工作，量级为数小时；属规划判断，没有受控实验，不宣称实际节省比例。

## 缺口与执行顺序

1. 已完成 exact-name 覆盖检查：A 6/16，Bopt 0/9（含 vsetvl）；缺合同清单见 REQUEST-INTRINSIC。旧复用表的“8/8”是对旧 RVV 指令复用的评估，并非统一库覆盖保证。
2. 监督者补库后，重跑 `python3 evidence/audit_intrinsics.py`，对别名使用已批准映射核实；不把 vmovq_n_s16 擅自替换为 vdupq_n_s16。
3. 第二阶段 a：检查实际 XNNPACK reduce 调用/init；在原版上做有限、非内存异常的 QEMU 对照，覆盖 rows=1/6/7/8/239/240/241/251/252/253、通道各尾分支及三 VLEN；区分 C-005 内正控与域外诊断。大 rows 候选先评估运行预算，超过两小时则交监督者。
4. 第二阶段 b：规则工具 v1.18，NEON 预处理 + X-C，R39 去 do-while；先小单元再整核；为 240/252 分组建立与共同逐列规格的连接。若需人工 C 补丁，补丁、等价理由和差分材料单列，交预审并停，签字前不进包。
5. 组装 `pkg/`，有限 coqc timeout/内存上限，配置 --jobs 32；检查全部 VC、StrategyCheck、B1、假设白名单、合同相等与变异、差分重跑、见证和调用闭包，从空目录跑 `python3 proof/check.py --jobs 32 --run-dir <空目录>`。未 rc=0 前始终记未证通。

预计工作：补库后为困难的整核证明，可能超过一个两小时运行窗口；单次预计超两小时的完整命令交监督者。本轮没有启动 QCP/Coq/QEMU，没有后台进程。

## v1.6 恢复更新（2026-11-12）

已完整重读 MSG-03b-v16 及最新共同要求；旧缺库停止状态解除。A16/16、Bopt9/9全覆盖。已继续原版/规则改写版QEMU差分、真实大rows反例、L1、C-005与RVV lane数学证明、min/doz C-body证明，候选包与fresh preflight入口见REPORT。

更正早期对R39的预期：规则R39只消除do-while(0)；本kernel的通道do-while(channels!=0)仍在输出中。本轮没有声称真实整核再次发生QCP崩溃，也没有为未证实的崩溃申请人工C补丁。R21已复制vext的重复实参，无须same宿主豁免。

v1.6后的外部语义待办是标准C floor；其诊断和推荐统一处理方案见REQUEST-INTRINSIC-v16.md。此前PLAN正文保留为历史，当前结果以REPORT及本轮status为准。完整C-body和所有公开闭包仍待完成。

## MSG-04c 更新

旧 rc=3 不是停工条件。当前继续完整 C-body、三 VLEN、桥接和门禁；L1 普通布局反例与最小 A_fixed rows 修复已落实，完整证明尚未闭合。新证据和所有部分运行边界见 REPORT.md 开头。
