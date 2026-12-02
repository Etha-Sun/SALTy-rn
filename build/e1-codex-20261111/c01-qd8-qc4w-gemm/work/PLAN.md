# E1 qd8-f32-qc4w-gemm-minmax：第一阶段复用评估

日期：2026-11-11。状态：第一阶段完成；等待监督者审阅及统一库补齐，未进入第二阶段，未运行 QCP/Coq/QEMU，未建立新的整核结论。

## 约束与身份

完整读取本 worker 的 `../BRIEF.md` 及其相对路径引用 `../../E1-COMMON.zh-CN.md`。按其“第一阶段……写 work/PLAN.md，写完就停”执行。已读当前论文交接入口、Introduction V2、实验设计、执行规范、E1 配对审计，并定位复用图、旧包和 W22 模板。当前分支 `vekto`；仓库存在大量其他任务的修改，全部保留。只在本 work 内新增文档，不提交 Git，不读取工作树 kernels/target。

目标是冻结的 A（SALTy-rn be16280c7）对 Bopt（optimized-rvv-kernels 80feb4564），RVV 分别覆盖 VLEN128/256/512。来源身份沿用监督者提供的抽取记录，本阶段未重新查询上游提交。当前文件 SHA256：

| 文件 | SHA256 |
|---|---|
| impl/qd8-f32-qc4w-gemm-minmax.A-neon.c | 3a234e610298f7998ea073c3c75940beece0ad5d4f5506394465fd902a647b40 |
| impl/qd8-f32-qc4w-gemm-minmax.Bopt-rvv.c | ce2ce80a9205768087b2474a2849ba29dcc4badd42b6f3a3d8f9a2d4edcd0f03 |
| impl/qd8-f32-qc4w-gemm-minmax.harness.c | 7bda74502d2a6b285db85fcb6342bf4cbcd784d65c51e711ea87cd2e5a214bb5 |

实测 A 与旧包 `impl/testNEON.c` 逐字节相等（亦作去注释 token 核对）。这不继承旧整核证明：旧 intrinsic 合同已被统一库取代，寄存器表示和浮点语义均须重新连接。

## A 与 Bopt 的差异

- A 每轮处理一个 16 列 panel，以四组 int32x4 累加；K 主循环步长 8，尾部按 2/4/6 分支，输入可能读满 8 字节。Bopt 主循环同时处理两个 16 列 panel（nc>=32），随后单 panel cleanup；每次 K 步长 2，权重预取仅在 k+2<kc 时推进。
- 二者 K 都上取偶数，panel 均为 `192 + 8*Kr` 字节（Kr 为上取偶数后的 K），权重每 K-pair 占 16 字节。Bopt 用 e8m1→e16m2→e32m4 的 widening 运算，A 用显式符号扩展和 vmlal_lane_s16。需要用逐 lane 模型证明 unpack、wrap32 MAC 与预取不变量。
- Bopt 的 e32m4 VLMAX 为 16/32/64；e8m1、e16m2 的容量也分别为 16/32/64。所有 vsetvl 请求最多 16，所以三种 VLEN 下均精确取得请求值。主路径 vl=16；cleanup vl=min(nc,16)。无需把硬件 VLEN 缩成单一值。
- A 已经是 `vshrq_n_s32(acc,4)` 再 `vcvtq_f32_s32`；原 fixed-point convert 仅在注释中。两端实际代码都先 ASR4 后转浮点，不需要额外添加 acc 被16整除的前提。
- A 在 AArch64 分支用 vfmaq，Bopt 用 vfmacc；需明确采用 AArch64 profile，保持普通乘 inv_scale 与后续 FMA 的顺序。不能把 AArch32 的 vmlaq 分支默认为同一目标。
- A 用传播 NaN 的 max→min；Bopt 原样使用 RVV vfmax→vfmin，可能丢弃 NaN。A 外层 do-while，Bopt 已为 while；不能从旧 RVV 的 do→while 补丁推导本次还需同一改写。
- A 要求 mr!=0 且 mr<=1，Bopt 仅断言 mr<=1。共同域以 A 的 mr=1 为准；指针容量、restrict、K 舍入和 panel 地址溢出边界须在公开合同中显式保留。
- 旧 spec 固定 cn_stride=64。原接口通过 cn_stride 允许 panel 间距；后续应审查真实调用依据，或把 packed 输出谓词推广为带 stride 的布局，不能无依据照抄为新域限制。

## 反例线索与测试风险

1. 旧 `repair.md` 保存的候选：mr=nc=kc=1、Kr=2；A 分配8字节，W panel208字节；ksum、packed权重、bias、zero_point 全零，filter scale=1，inv_scale=qNaN，lo=-1，hi=1。预测原 A 得 NaN，Bopt 得 -1。当前只核对代码与旧记录，尚未在本次 A/Bopt 上执行，不能报告为新反例。
2. 按 L1 核查 XNNPACK 调用及参数 init；按 P-NaN 保留原版不等价主结果，简单修复单列 `[VEKTO-V-候选]`。NaN bits 的暂停决定与 NaN 丢失差异分开处理。不能把 RVV 交换 min/max 操作数当成有效修复；需审查 self-NaN mask/merge 与 NaN bounds 处理，并经批准的规则工具/变体流程生成，禁止手改源码或自造 intrinsic 合同。
3. 原 harness 是 scalar gold 对 RVV、容差比较，并非 A 对 Bopt 的整核等价门禁。它以 `vsetvlmax_e32m4()` 作为 NR 打包，VLEN256/512 得32/64，但 Bopt 固定 NR16 panel；这可解释历史大 VLEN 测试异常的一个候选原因，尚未执行确认。第二阶段应新建测试驱动，保持原 harness 快照；用 NR16 的同一 packed 输入调用实际 A/Bopt，测试 nc=1..尾部、16/17/31/32/33/多 tile 与奇偶 K，保留输出空洞哨兵。
4. 原 harness 的 fabsf 比较不能检出 NaN 差异；门禁必须显式检查双方 NaN 分类及冻结的观察关系，不能用宽容差掩盖差异。浮点观察关系先审查旧 `same_value`（NaN 同类、±0 数值相等）是否适合本轮，不擅自放宽。

## 复用资产与必要重做

旧包根目录：`build/qcp-kernel-framework/verification/qcp/verified/qd8-f32-qc4w-gemm-minmax/`（仓库相对路径）。

| 资产 | 复用方式 | 限制 |
|---|---|---|
| proof/coq/Qd8Phase/IntegerFold.v | wrap32、chunk、dot32 单模化及 signed32 引理优先直接复用 | 文件自身注明实际 C intrinsic/packed 资源连接不由该文件证明 |
| proof/coq/QC4W/NibbleModel.v | signed4 解码、ASR、K 舍入、panel 偏移与两步 MAC | 接到统一库的无符号位模式 lane；先独立编译依赖 |
| QC4W/MatrixModel.v、ApiModel.v、PublicModel.v | panel/输出模型、内存不变量、caller 与比较器结构 | 审计 stride/容量和观察关系；不能沿用旧模型的 NaN 失真 |
| GemmSpec/FmaModel.v、IntrinsicModel.v | 数值阶段与旧模型对应关系的参考 | intrinsic 合同完全不用旧版；必须证明到统一模型的桥接 |
| QC4W/NeonModel.v、Layouts.v 及旧 NEON 注释/证明 | 仅复用算法、尾部分类、地址汇合、策略经验 | 旧逐字段寄存器/按值结构体不能直接继承，迁移到 X-C 和数组字段 |
| repair.md、proof/native 与原反例资产 | 复用反例数据、packed 生成和边界测试思路 | native 不是 C/QEMU 原 ISA 复现；旧结果不是新运行 |
| W22 pkg-v3/proof/check.py、proof/lib/contract_eq.py、scan_goal 等 | 空目录门禁、逐字合同比较/变异、call closure、witness、B1、partial 与 status 框架 | 清除 W22 专用实现与旧合同假设；普通 helper 执行真实函数体 |

Bopt 双 tile 不变量、预取读取范围、widening 算术桥接、三个 VLEN 整核 VC 为新增工作。旧 NEON 完整目标曾约88MiB、16GiB下 OOM，不能承诺“易核”快速闭合。复用估计可省去大部分 nibble/布局/整数模型的从零开发，约节省模型准备工作的50%–70%（规划判断，非实测节省）；整核成本不能由此比例推算。

## 统一库缺项与校验

统一库 `build/e2e3-workers-20261106/intrinsics-v1/` 的 SHA256SUMS 已实际核对：244项，0不匹配。读取裁定1–20及后续更新；合同只能引用统一库，不能在包内补写。按原函数与标准 qcpo_/qcp_p_ 名称核对：Bopt 共16种 intrinsic（15种向量操作加 vsetvl），已有8种，缺8种；A 两个预处理分支合计26种，缺8种。

精确缺项、位置和建议语义见 [REQUEST-INTRINSIC.md](REQUEST-INTRINSIC.md)。缺项是本阶段明确阻塞；不运行 lowering/QCP 来绕过。

| 库文件 | 当前 SHA256（第二阶段建 ledger 时必须重新钉住补齐后的版本） |
|---|---|
| SHA256SUMS | cab8b7dd05cc94acfe1d63205c30a5a536ff4f2261dd3360aedd8e763c1138fd |
| neon/neon_contracts.h | a459b5ddedd456d135e80664137c99cdb639667bcaba6b722580b2e64592cb84 |
| neon/NeonLib.v | b9bcf898b6e0b5d0d4148c2e21f2f8998beb9cfdfabf29949ffc2fea25101934 |
| rvv/rvv_contracts_vlen128.h | 92a0d7aa8b9d9b7e3e0d378acd314f21d4bda93b15e1e7ffeba3a9247c5d3f64 |
| rvv/rvv_contracts_vlen256.h | 3b15b6c80a1543e5204e8b4bc4264243f080af368bac16ce954019526b30133c |
| rvv/rvv_contracts_vlen512.h | 487f673a5d5bfe32c98622f7d1eafa764cfabda8cf90b7befd3bf09530137513 |
| rvv/RvvArray.v | 0915a39c8d2ad50770f4d38483857bcd36c54cb67c68a14961221003f9b62f93 |
| rvv/RvvModel.v | ef16a7abdda37eefd889348cb4f38c2511091b48793dd481e157ba4bc1169594 |

## 第二阶段计划（尚未授权启动）

1. 监督者审计划、补统一库并提供冻结校验和；先独立编译整数/nibble模型及依赖，审 call closure、类型转换、helper round_up_po2 和当前规则工具覆盖，固定 v1.15 工具及 config-neon-xc 的 SHA。
2. 从空 pkg 按 W22 结构建立 spec/impl/proof/ledger，冻结共同输入域及观察关系；用实际 A/Bopt 的 NR16 驱动在三个 VLEN 上重放原候选反例和非空见证，核实调用条件。NaN 修复另存 variants，不覆盖原版。
3. 用批准的工具生成 NEON X-C 和 RVV 指针化程序；引用统一合同、增加注释与已证策略，证明 A 与 Bopt/Bfix 各自函数体及 caller。旧 NEON 成功日志仅作为来源，不采用旧生成目标为本次证明。
4. 门禁严格比较签名和 With/Require/Ensure，仅归一空白；做变异负控，完整 B1 扫描、call closure、STANDARD 假设审计、非空见证；门禁现场重跑 intrinsic difftest 和原 C/QEMU 反例、执行普通 helper 原函数体。ledger 检查 AArch64 FPCR、RVV frm=RNE、编译选项（含适用的 -ffp-contract=off）、不观察异常标志等边界。
5. 新运行全部 `--jobs 32`，每个 coqc 有 timeout、内存<=32GiB，按共享池协调总预算，不擅自降并行配置。完整命令 `cd work/pkg && python3 proof/check.py --jobs 32 --run-dir <空目录>`；部分运行必须非零退出且 status.json 标 partial，并记录完整 argv。每轮保留新 run 目录，不覆盖历史证据。

预计：补库完成后，模型/接口迁移与原反例驱动约1–2小时，双 tile/NEON 重生成与完整门禁约数小时以上，不承诺2小时内完成。完整运行若预计超过2小时，按共同要求提供准确命令与资源参数交监督者执行；同一 VC 连续失败3次换思路或记录后跳过，不反复盲试。性能未测，不声称修复无代价。

需要监督者：补16项 intrinsic；审阅本计划后决定第二阶段启动；审查公开 stride 域、观察关系及后续 NaN 变体生成支持。当前没有新的条件、公理、源码补丁或证明结论。
