# c11 E1 x32-transposec 计划与复用评估

**MSG-05a 后状态：** 已钉 v1.19.0 与 v1.6.1，原版 NEON lowering 和新工具差分通过。继续建立了允许未初始化输出的整核 option 内存模型和 token 不变的注解；三个真实 scalar helper 的 13 个 VC_Correct 字段已证明。未补丁 NEON 在真实 QCP 中 rc=139；单行 bh=bh 候选在包外诊断中完成符号执行（387 个字段，内核 374 个），类型检查与 B1 通过，尚未证明内核义务。需审核签字的精确补丁在 manual-rewrites/；RVV 则触发通知预告的 QCP-017，已记 REQUEST-INTRINSIC-v161.md。最新主目标状态见 REPORT.md。

**MSG-03c 后的更新：** 已转向不依赖 NEON 的 RVV 整侧任务，但在真实 C 调用到库的接口处确认 v1.6 的 signed stride 使用 QCP 32 位 long。三种 VLEN 的实际 VC 和原生 RV64 静态断言给出不一致，Coq 已反驳 raw goal 的纯值等式；详见 REQUEST-INTRINSIC-v16.md、REPORT.md。新的共享库签名阻塞独立于 R52，当前不能声称“只差 NEON”。

**恢复更新（MSG-03b-v16，2026-11-12）：** v1.6 补库已验清，原 11 项缺项全部解决。已继续第二阶段 a（QEMU 与 L1）和独立 RVV 模型证明，结果见 REPORT.md、audit/L1.md。当前整核阻塞为规则工具 R31 对已初始化 vzip tuple 的 val[k] 投影拒绝，已给 REQUEST-TOOL.md；未通过整核门禁。下文保留初始计划，不将旧的等待补库状态视为当前状态。

2026-11-12 UTC。分支 `vekto`。已完整读取 BRIEF 和 E1-COMMON（含追加节）；BRIEF 的继续执行要求覆盖共同文件早先的“第一阶段写完就停”。当前发现共同文件明确列出的停止条件：统一 intrinsic 库缺合同，见 REQUEST-INTRINSIC.md。

## 目标与源码差异

- A：`impl/x32-transposec.A-neon.c`，交付来源为 SALTy-rn `be16280c7`，入口 `test_neon`。NEON 2×2 tile，vzip，宽尾通过 o1=o0 和高列先写解决；高度尾只存单 lane。外层 do-loop 在宽度零时仍执行。
- Bopt：`impl/x32-transposec.Bopt-rvv.c`，交付来源为 optimized-rvv-kernels `80feb4564`，入口 `xnn_x32_transposec_ukernel__8xv2_rvv`。高度方向 e32m2 自适应 VL，宽度方向 8 列；两组 4 段跨步载入与 store 交错；1–7 列尾部用 switch 和 2/3/4 段载入。固定 VLEN128/256/512，VLMAX 分别为 8/16/32。
- Bopt 将字节 stride 除以 4 后做部分地址计算，A 直接按字节移动；需核对实际调用者的 stride 对齐保证，不能无依据增加条件。两边保留入口 assert。
- 当前只读取分配的原版副本，未读取工作树 `kernels/target/*.c`；源码 SHA256 和库/工具 SHA256 见 audit/intrinsic-coverage.json。来源提交的独立 blob 核对尚未做。

## 差异候选与合同

- 历史反例 width=0、height=1：A 写 input[0]，旧 RVV 保持初值；Bopt 从控制流看也不写。此项是历史证据和待复现实验，当前没有执行 QEMU。目标使用已给定 C-006/C-022（宽、高 >=1），不能把域外差异作为域内 bug。
- 高度零时两边都不写有效输出，但 A 仍执行指针相关计算；不做访存范围实验。
- 正尺寸重点检查奇宽时两列输出别名的最后写入、奇高、switch 全部尾部、跨 VL 边界，以及 stride/整数算术。暂未发现目标域内确切反例。
- 观察为全部有效转置 u32 的精确位值；双方各自未写位置保持原值。输入/输出分离采用 [VEKTO-C-018]。
- A 每行读取到偶数列边界：可读范围候选 `(H-1)*IS + 8*ceil(W/2)` 字节；仅代码分析，后续查 XNNPACK 分配前提。步长对齐、对象地址范围、断言算术的适用条件仍待调用路径核实，不在本轮直接采用新条件。

## 复用

1. 必须使用 `build/e2e3-workers-20261106/intrinsics-v1.5/`。声明覆盖核对发现 14 个不同 intrinsic 中 3 个已有、11 个缺失；RVV 在三个 VLEN 的合同头均缺同样 8 个。不得复制旧合同补洞。
2. 旧 `build/qcp-kernel-framework/verification/qcp/verified/x32-transposec/`：参考 `proof/coq/{Geometry,ZipBridge,SignedStrideFacts,StrideModel,ObservationModel,ObservationFacts,StateObservation}.v`。其中 signed stride 和点态转置几何最有用；旧包改过零尺寸行为、RVV 也不是 Bopt，不能继承证明信用。模型迁移后需重新编译。
3. `build/e2e3-workers-20261106/rechecks/w26x/pkg/`：复用 check.py 和 proof/lib 的十个门禁结构、逐字合同检查、B1、witness、call closure、partial 非零、差分重跑和 status 命令记录；几何/观察引理按需迁移。W26 是 NEON tbl128 4×4 对 SSE，不是本任务 2×2 对 RVV，不能直接复制内核证明。
4. W26 已签字自赋值补丁只覆盖通知列出的原始补丁内容及 SHA；不推定它自动批准本任务的不同补丁。若出现 QCP-006，准备独立精确补丁及等价说明，走审核流程。
5. 规则工具使用仓库 v1.18.0，已核对版本常量；尚未执行 lowering。新策略可在包内写，并编译 StrategyCheck 和检查 assumptions。

## 后续步骤与工作量

1. 监督者补统一库并发布新 SHA256SUMS 后，重新核对覆盖；不自行写 intrinsic 合同。
2. 第二阶段 a：原版 include harness，AArch64/QEMU 与 RVV/QEMU VLEN128/256/512 对照独立标量 oracle，覆盖历史零宽差异和正尺寸；查固定 XNNPACK 调用/init/setup，记录 L1 可达性。可读范围只做静态分析。
3. 第二阶段 b：v1.18 lowering，证明普通 helper、A 与三种 Bopt、等价调用者，统一库合同逐字绑定，编译策略和完整 VC_Correct、逐字段 assumptions、非空 witness；门禁包含合同变异检查、原版反例重跑、difftest 和 copy 体执行检查。
4. 最终 `pkg/` 从空目录运行 `python3 proof/check.py --jobs 32 --run-dir <新空目录>`。每个 coqc 有 timeout 和 <=32 GiB 内存限额；共享资源先协调，不降低配置 jobs。预计超过两小时的完整命令交监督者运行。

预计补库后属于数小时以上的难任务，整核重证成本尚无测量。可复用门禁框架和几何方法，不能声称节省确定百分比或继承 W26 的 76 分钟运行时间。当前不组装缺合同的伪完整包。
