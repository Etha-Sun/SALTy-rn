# c18 qs8-vmul-minmax-fp32 计划

2026-11-11；分支 vekto；写入范围仅本 work/。已完整读取 ../BRIEF.md 与 ../../E1-COMMON.zh-CN.md，按 BRIEF 的 11–12 新流程，计划完成后继续，遇共同要求明确停止条件才停。采用统一库 intrinsics-v1.5、规则工具 rvv_ptr_lower 1.18.0。

## 目标和差异

A=impl/qs8-vmul-minmax-fp32.A-neon.c（be16280c7）；Bopt=对应 Bopt-rvv.c（80feb4564）。身份摘要钉在 audit/intrinsic-coverage.json；不读取本地 kernels/target。主观察关系为逐字节严格相等；±1 只作为 [VEKTO-R-候选] 单独结果，不能替换主结果。

A 每次处理 8 字节，尾部读 8 lane，按 4/2/1 字节存出；整数乘积转 float、乘 scale，再加 magic bias，reinterpret 后做饱和减法、窄化、clamp。Bopt 使用 e8m2/e16m4/e32m8，同宽 VLMAX=VLEN/4，即 32/64/128；主循环每次两块，尾部 vsetvl；fused vfmadd 加输出零点后 vfncvt 到 i16，再 vnclip 到 i8。端点 clamp 可跳过。循环组织和数值路径都不同。

内存合同候选：正 batch，A 的两输入具有 batch+7 可读空间，输出 batch 字节；输出与输入/参数资源分离 [VEKTO-C-018]。只做可读范围代码分析。AArch64 FPCR RN/FZ=0/DN=0/AH=0；RVV frm=RNE；编译前提 -ffp-contract=off。参数范围不能直接沿用旧包或用来排除反例，须核查固定 XNNPACK 调用/init。

## 反例方向与 L1

DIV-003 提示为舍入差异（可能差 1），需要在原版 A/Bopt 上新跑 QEMU。优先找有限、合法 scale 和 signed8 输出零点的 tie/near-tie：NEON 的先乘后 magic-bias 舍入，与 RVV 的融合加零点后取整可不同。不得预先断言全域差值至多 1。

旧包 proof/native/counterexamples.c 的有限例 scale=0x1.b972e4p+21、output_zero_point=-13783，以及负 NaN 例，仅是历史 B0/修复版本线索；并非当前 Bopt 的已复现反例，也不是 L1 可达证据。原 harness 参数 scale=0.02、az=5、bz=-3、oz=7 可作为正常路径线索。恢复后先查 XNNPACK init/operator/tester 的合法参数范围与 ±1 依据，再在原版 QEMU 验证（VLEN 128/256/512，主循环和尾部均覆盖）。

## 复用

1. 统一库 intrinsics-v1.5：neon/neon_contracts.h、NeonLib.v、rvv/rvv_contracts_vlen*.h、RvvModel.v/RvvArray.v；缺项见 REQUEST-INTRINSIC.md。禁止从旧包复制 intrinsic 合同。
2. 旧 verified/qs8-vmul-minmax-fp32：spec.c 的布局/内存框架，proof/native/counterexamples.c 的数值诊断方法，proof/repair.json 的差异分析；旧 RVV 已修成 magic-bias 算法，不能移用其整核结论。旧包大规模 record-helper/VC 与新库接口不同，不能直接带入历史 .vo。
3. w22-e3-f32qs8cvt/work/pkg-v3/proof/check.py：门禁结构、partial 非零退出、合同逐字比较与变异检查、QEMU/difftest 重跑、witness、closure、Print Assumptions。需按本核重建，不能照抄通过状态。

粗估可复用门禁框架及内存/布局思路，免去重新设计；节省约 1/3 工程组织工作（主观估计，无对照计时）。数值桥接及 Bopt 两块循环证明仍需新写。

## 缺项与工作量

原生调用清单对齐 pointer 合同名后，NEON 26 项中 3 项缺失；RVV 13 项中 12 项缺失，三种 VLEN 相同。详见 audit/intrinsic-coverage.json（原件、库头、SHA256SUMS、规则工具均记 sha256）。这只是接口覆盖审计，不是语义测试或 lowering 验证。

补库后：阶段 a 做 L1 和 QEMU 原版反例；阶段 b 做独立严格反例结果与 [VEKTO-R-候选] 关系证明、pkg 门禁。预计完整证明可能超过 2 小时；须将长运行命令及资源交给监督者，不能虚报工期。所有新批量验证配置 --jobs 32，coqc 有限 timeout、每进程不超过 32 GiB，先协调共享资源。

当前触发共同要求“库缺 intrinsic”停止条件，完成缺项请求和 REPORT 后停止，不自行扩库、不改 C。

## 2026-11-12 UTC 恢复（MSG-03b-v16）

新消息和更新后的 E1-COMMON 已完整读取。统一库切至 v1.6，清单 sha256=c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f。上轮全部缺项已解决；历史停止状态撤销。完整门禁仍需所有 body/bridge/spec 的闭包；不得使用 Coq 战术级 timeout，进程外 timeout 保留。

先做原件 QEMU 和 L1：选定合法参数 a=b=1、az=bz=0、scale=0.5、oz=1，已复现 A=1、Bopt=2。11 配置及降低差分、Coq 统一库组合和数值结构引理均继续推进；详细状态以 REPORT.md 和各运行 status.json 为准。
