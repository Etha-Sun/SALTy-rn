> 最终状态（2026-11-12）：C-017 下原版 A/Bopt 整核条件等价已完成；原目录和只复制 pkg 的搬移完整门禁均 rc=0，各 67 项通过。最终结论与证据见 REPORT.md，下文保留历史计划。

> 2026-11-12 HANDOFF-c12 更新：撤出 V-002 主包；新目标为 C-017 下原版 A ≡ 原版 Bopt。保留原版 NaN→Inf 反例。复用数值桥、A 侧全部证明、策略和门禁，重新生成原版 Bopt 的实际义务；统一库 v1.6.2、规则工具 v1.19。此前计划为历史。

> MSG-03c 更新：V-002 已采用批准的语义补丁路径。全域模型桥及双侧全部义务已完成；正在执行完整门禁与包搬移复检。下文为历史计划，最终证据见 REPORT.md。

> 2026-11-12 更新：MSG-03b-v16 已完整读取，统一库改为 v1.6，原版缺项全部解除；已进入第二阶段。下文保留初始计划，当前进度以 REPORT.md 为准。

# c12 f32-f16-vcvt 执行计划

日期：2026-11-11。分支实际为 `vekto`。只写当前 work；保留所有其他本地工作，不提交。

## 目标及差异

A 为 impl/f32-f16-vcvt.A-neon.c（SALTy-rn be16280c7），Bopt 为 impl/f32-f16-vcvt.Bopt-rvv.c（optimized-rvv-kernels 80feb4564）。精确 SHA256 见 intrinsic-audit.json。未读取 kernels/target。

A 每次处理 8/4 个元素并处理 1–3 元素尾部，保留 NaN 检测和 0x7e00 选择。Bopt 使用 e32m8/e16m4 软件流水、预载及 final drain，删除 NaN 路径，且将后一次缩放及加偏置融合为 vfmadd。RVV 需要覆盖 VLEN128/256/512（VLMAX32/64/128），全称量化符合 vsetvl_rel 的 VL 选择函数。

输出观察为逐元素 uint16 精确位相等，全 binary32 输入域。采用 [VEKTO-C-018] 输入输出分离。A 尾部的 4 元素窗口只做代码分析，必须写可读范围合同；结合 v1.5 mixed_full 表示有效前缀和未定义后缀，不以 n+3 个已定义数值作为不必要的缩域。

## 反例与变体

历史 BOPT-002：batch=4，input[0] bits=0x7fc00000，A=0x7e00、Bopt=0x7c00，已有三 VLEN QEMU 证据。本轮尚未重跑。L1 调用证据入口为 research/bugs/bopt/BOPT-002-f32-f16-vcvt-nan-to-inf.zh-CN.md；NaN 可达，不能加无 NaN 前提。

主结果保留 A 与原 Bopt 不等价。V-002 Bopt_fixed 候选需在主循环和 final drain 都恢复 NaN 检测/0x7e00 选择，再拼接原输入符号。由规则工具支持的修复规则生成；若需要新增 C 规则则按共同要求交监督者。FMA 与 A 两次舍入之间需证明缩放精确或建立更直接的最终位等价，不能照抄旧 B0 结论。

## 复用

- 旧包 build/qcp-kernel-framework/verification/qcp/verified/f32-f16-vcvt：优先复用 spec.c 的观察关系思路，proof/coq/{IntegerModel,LaneModel,PackModel,Model,FloatFacts,NanFacts,ProgramFacts,ProgramModel}.v 的数学分解、尾存储与循环证明方法。旧 shim、固定 min(AVL,32)、QCP 浮点 NaN 语义均不能直接继承。
- 复用图给出 13/14 的高复用估计；这是旧资产评估，不是本轮完成率。旧 typed VC、.vo、历史成功不能计为新整核证明。
- w22-e3-f32qs8cvt/work/pkg-v3/proof/check.py 的门禁结构：源码身份、调用闭包、合同逐字比较及变异检查、重跑 difftest、witness、真实 C/QEMU 反例、Print Assumptions、partial 非零退出及完整 status.json。
- 统一库必须使用 intrinsics-v1.5（包括 mixed_full 策略及策略证明），规则工具实测版本为 rvv_ptr_lower 1.18.0。后续 ledger 钉文件散列及 SHA256SUMS；不得复制旧 intrinsic 合同代替。

## 缺什么及执行顺序

已完成静态 provider 覆盖核对：NEON 31 个调用中有 11 个 provider、缺 20 个；RVV 15 个调用中有 4 个 provider、缺 11 个，三个 VLEN 相同。见 REQUEST-INTRINSIC.md 和可重跑 audit/check_intrinsic_coverage.py。这是 E1-COMMON 明确停止条件。

补库后：先核验新库身份和覆盖，重跑 BOPT-002 真实原版 QEMU 反例并核对固定 XNNPACK 的 L1；生成修复变体、做跨流水/尾部/NaN/有限边界差分；再做统一库数学桥接、小单元 QCP、全核与 spec 证明，组装 pkg。最后从空目录运行 python3 proof/check.py --jobs 32 --run-dir <空目录>，完整 rc=0 才计修复变体整核通过。

每个 coqc 设置有限 timeout、内存至多 32 GiB，协调共享资源；预计超过 2 小时的完整运行交监督者执行，不擅自启动。补库前无法可靠估计证明时长；数值桥接和新库下资源证明可能超过 2 小时。不会因 BRIEF 的“易”标签假定快速完成。

BRIEF 最新流程覆盖共同要求中旧的“第一阶段写完就停”；本轮停止仅因为实际库缺 intrinsic。
