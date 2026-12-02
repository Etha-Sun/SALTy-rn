# c16 qs8-vcvt 计划与复用评估

> MSG-03c 更新：修复流程已明确批准并实施，v1.6 缺项全部解除。Bopt_fixed 回归、算术桥、尾部通用引理及全部类型的实际 VC 均已有开发编译证据；正在从空目录执行完整门禁。共享工具 1.19 漂移被门禁拒绝，已将同哈希的 1.18 副本冻结到包内。最新结论以 REPORT.md 和 fresh status.json 为准。

任务依据：完整读取 `../BRIEF.md`、`../../E1-COMMON.zh-CN.md`（含全部追加节）。BRIEF 后追加的“写完不用停”覆盖共同文件第一阶段的旧停止要求；库缺 intrinsic 仍是明确停止条件。当前分支 `vekto`，共享仓库存在大量无关本地工作，本 worker 只写当前 work，不提交。

## 目标与差异

A 为 SALTy-rn be16280c7 的冻结 NEON；Bopt 为 optimized-rvv-kernels 80feb4564 的冻结 RVV。目标 profile 为 VLEN 128/256/512，精确输出字节相等；原版不等价保留主结果，另证明 `[VEKTO-V-候选] Bopt_fixed`。不修改原件。

- A：8 lane 块及 4/2/1 尾存；16 位计算 `izp-x`，左移 7 位，以 `-multiplier` 做 qrdmulh，16 位饱和加 ozp，最后 clip8。
- Bopt：e8m4/e16m8 动态 VL、预载流水线；izp/ozp 截成 i8；multiplier 截成 i16 后左移 7 位再截成 i16；先 clip8 再饱和加 ozp。倍率和饱和顺序均改变语义。
- A 的 INT32_MIN 取负及 Bopt 对负标量左移有定义域问题，不能直接继承旧包“全 int32 multiplier”的修复版结论。真实 init 域须核对 XNNPACK 源码，不能为证明任意缩域。
- 内存：[VEKTO-C-018] 输入输出分离；A 尾载需要已初始化的可读范围（旧包用 batch+7）。只做范围代码分析并写 Require，不做触发实验。整数输出按位相等，不观察 QC/vxsat。

## 反例与 L1

复用已收录 BOPT-005 的具体用例，以下是历史证据，不是本轮新运行：

| x | izp | multiplier | ozp | A | Bopt | 根因 |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 0 | 256 | 0 | 1 | -1 | 预移位截断 |
| 1 | 0 | 512 | 0 | 2 | 0 | 预移位截断 |
| 127 | -128 | 255 | -100 | 127 | 27 | 提前 clip8 |

历史 L1 链为 XNNPACK 867d5a34 的 tensor 检查 → unary subgraph → unary-elementwise-nc → config → microparams-init → setup/context 调度；上面参数由真实 init 产生。恢复后须重新核对这些源码位置并执行原 C/QEMU，不能用 m<256 或 ozp=0 排除合法反例。

## 复用资产

1. 必须使用统一库 `build/e2e3-workers-20261106/intrinsics-v1.5/`，已读裁定 1–26。核对结果见 `intrinsic-audit.json`；不自定义 intrinsic 合同。
2. 旧 qs8-vcvt 包：`proof/coq/Model.v` 的 qcv_qrdmulh_equiv、qcv_rvv_clip15 和 ProgramModel/MemoryModel 的数学/内存方法。旧 A/B 均修复、旧 profile 128、旧合同已失效，不能复制其准入结论或旧 intrinsic 合同。
3. w22-e3-f32qs8cvt/work/pkg-v3 的 check.py、ledger、合同相等及变异门禁、fresh 构建、部分运行非零退出、B1 扫描、witness、闭包审计结构。已读 check.py 入口与 ledger；其包内旧合同和旧工具不得沿用。
4. BOPT-005 已有真实 init 与三 VLEN 原程序复现，优先复用其 replay/analyze 结构，不从零搭 harness。c15 当前只有原始 impl，尚无新证明可复制。

预计可复用数学和门禁结构约一半；旧 VC 无法直接移植。本估计不是受控成本实验。补库后约需 1–2 小时初步组装/诊断；若完整运行预计超过 2 小时，按共同要求交监督者运行。token 成本由平台 usage 汇总，本地不可观测时记未知。

## 缺口与恢复顺序

当前统一库缺 NEON 3 个、RVV 7 个源程序 intrinsic（各 VLEN 均缺）；详见 REQUEST-INTRINSIC.md。因此触发共同要求明确的停止条件，不能自行补合同或用旧合同绕行。

恢复后顺序：补库并钉 SHA256 → 第二阶段 a 原版 C/QEMU 与 L1 复核 → 用 v1.18 规则工具检查可接受的修复路径（保留流水线，恢复 A 的算术/宽加法顺序；如需缺失规则则报告停止）→ 第二阶段 b 三 VLEN QCP、Coq、spec 比较器及完整门禁 → 从空目录 `python3 proof/check.py --jobs 32 --run-dir <空目录>` → REPORT。每 coqc 有限 timeout、≤32 GiB，先检查可用聚合预算。没有运行成功前不声称已组装合格 pkg。
