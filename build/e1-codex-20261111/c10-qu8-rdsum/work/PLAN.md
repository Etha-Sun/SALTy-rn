# c10 qu8-rdsum：复用评估与执行计划

日期：2026-11-11。分支实际为 `vekto`。仅在本 work 目录写文件，不提交、不改共享库或其他 worker。已完整读取 ../BRIEF.md、../../E1-COMMON.zh-CN.md（含追加各节）与当前论文交接的优先阅读材料。BRIEF 的 11-12 流程覆盖共同要求旧的“第一阶段写完就停”：通常应直接继续第二阶段；但目前已命中“库缺 intrinsic”停止条件。

## 对象与差异

- A：`impl/qu8-rdsum.A-neon.c`，SALTy-rn `be16280c7`，SHA256 `513063b3667ea19323f67b1c8076e6aa34be3a475adaf7e22e9cd1c8701f6054`。
- Bopt：`impl/qu8-rdsum.Bopt-rvv.c`，optimized-rvv-kernels `80feb4564`，SHA256 `9228009b487eb961305375260f32e01bc42b6356146d58bd3f24f0675c2ff05a`。
- A 按 32 列主块和 8 列尾块，按 7 行分组、最多 252 行进行 u16 累加，再扩展为 u32。不足 7 行时使用 zero 行。两处 `int r = rows`、尾部 `int num_batches = floor((rows + 251) / 252)` 有截断/加法回绕问题。
- Bopt 用 e32m8 的 vsetvl 分列，u8m2 读数，u16m4 树形汇总 8 行，批量最多 256 行后扩展加至 u32m8；余下 1–7 行独立读取。rows/batch 计数使用 size_t，不读 zero/params。
- 比较目标是初始输出加该列输入和，按 2^32 取模后精确相等。VLEN128/256/512 全覆盖；相应活动 lane 上限为 32/64/128。vf 为全称参数，不能新增公理固定 vsetvl。

## 反例与条件

XNN-002 历史真实反例：rows=2^31，channels=32，stride=32，输入仅首字节为 1，其余零，输出初值零；A 得首列 0，Bopt/参考得 1。该结论来自历史 QEMU，不是本轮新运行。证据和 L1 线索见 `research/bugs/xnnpack/XNN-002-qu8-rdsum-rows/README.zh-CN.md`（相对仓库根）。该报告已经追查 reduce-nd / operator-run / config，并记录 AArch64 默认 u16 同根因；不采用 rows<=INT_MAX 缩域。

修复目标单列为 `[VEKTO-V-005] A_fixed ≡ Bopt`，保留原版不等价主结果。复用已授权的行计数 size_t 与安全 ceil 思路，不能直接抄旧兼容补丁：旧补丁还改变 do-while，并引入 helper，需由 v1.18 规则工具合法生成，或进入人工审核流程。受限 current_batch 继续用 int，避免无符号减 7 下溢；避开 QCP-017 的宽 unsigned→signed 转换。

内存条件只做代码分析：输入行所需 padding（A 的 16 字节读窗）与 zero 可读范围在合同中写明；输出与输入分离使用 `[VEKTO-C-018]`。不运行触发访问范围问题的实验。修复后公开条件需核查不回绕地址布局、正 rows/channels 和初始输出读写所有权；不因证明困难增添输入上界。

## 复用

1. 必须引用 `build/e2e3-workers-20261106/intrinsics-v1.5/` 的统一合同；已读裁定及 NEON/RVV 设计，按 SHA256SUMS 验证四份相关头文件，记录见 audit/intrinsic-inventory.json。不得复用旧 shim 合同。
2. 旧 `build/qcp-kernel-framework/verification/qcp/verified/qu8-rdsum/`：参考 spec.c、proof/coq/Model.v、BatchFacts.v、NeonBatchFacts.v、NeonLaneStep.v、MemoryModel.v、OutputModel.v 及反例/修复记录。原理层的整数列和与取模、252 行上界有复用价值；必须桥接统一库表示，新 Bopt 的 8 行树形和/256 行循环不能继承旧证明。
3. 复用图判定 medium，新族为 vwaddu_vv / vzext_vf2。模板采用 `w22-e3-f32qs8cvt/work/pkg-v3` 的 ledger、check.py 门禁、命令记录、partial 与假设审计结构；不继承其通过结论或旧工具版本。
4. 规则工具仓库当前版本已核对为 1.18.0，哈希记录在 audit JSON；后续包内固定副本。c09 当前只有 impl，暂无新包可复用。

## 当前缺项与预计工作量

准确合同名映射扫描发现 9 个 NEON、7 个 RVV 必需合同缺失（RVV 三份 VLEN 头均缺），详见 REQUEST-INTRINSIC.md。它们在整个算法中实际使用，不能删去或用包内合同替代。现按共同要求停止，等待监督者补库。

补库后预计工作顺序：第二阶段 a 原版 QEMU 反例与正常差分、重新核对 L1；第二阶段 b 工具生成 A_fixed/两侧指针形式，桥接旧整数模型、证明 NEON 和 Bopt 三 profile，组装比较入口与完整调用闭包；最后从空目录执行 `python3 proof/check.py --jobs 32 --run-dir <空目录>`。每个 coqc 有 timeout，内存不超过 32 GiB；预计单次完整运行超过两小时则只写明确交接命令由监督者运行。证明开发本身预计数小时，缺库期间不作完整运行耗时承诺。

完整门禁必须包含：合同逐字核对与变异；真实 intrinsic 差分重跑；C/QEMU 原版反例；所有命令/退出码与 partial 非零；固定工具哈希；执行真实 min/doz 及工具生成 copy 函数体；B1 扫描、StrategyCheck 和 Print Assumptions 白名单。没有这些不签发 rc=0。

## v1.6 恢复（MSG-03b-v16）

库已改钉 v1.6，全部原请求覆盖；按更新后的要求继续，不再因旧缺库停止。R21 已消除本核 vext 同参问题。新的证明脚本不含战术级 timeout。当前实际进展、命令及剩余工作以 REPORT.md 为准；旧版本审计与报告单独保留。
