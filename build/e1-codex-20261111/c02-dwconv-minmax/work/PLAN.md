# E1 f32-dwconv-minmax：第一阶段复用评估

日期：2026-11-11。状态：**计划已完成，停止等待监督者审阅；缺少统一 intrinsic 合同。未开始第二阶段，未建立新等价证明或 C/QEMU 反例。**

## 1. 已读要求与身份

已完整读取 `../BRIEF.md`、`../../E1-COMMON.zh-CN.md`，并按项目入口读取 PAPER-EXPERIMENTS-HANDOFF、Introduction V2、实验设计、执行规范和 E1 配对审计。另查阅复用图的本 kernel 条目、旧包 README/功能与内存模型、统一库裁定 1–20 及后续更新、NEON/RVV 设计相关部分，以及 W22 pkg-v3 门禁结构。

实际分支为 `vekto`；仓库存在大量其他本地改动，本轮未触碰。只读取本工作目录冻结的 A/Bopt/harness，没有读取仓库工作树 `kernels/target/*.c`。本轮仅产出此计划与补库请求。

| 对象 | 固定身份 | 本地文件 SHA256 |
|---|---|---|
| A | keaganchern/SALTy-rn@be16280c7，kernels/source/f32-dwconv-minmax.c | bdb7f141b37fc1f90c29f7ad39b40f34f5c67d44feac1c56529ea995b0fc177e |
| Bopt | keaganchern/optimized-rvv-kernels@80feb4564，冻结 RVV 文件 | cdf02bdcc859ec06f618f281b0ef51f1dd2d19774b79bdc3018e5f53873d388f |

上述来源由任务卡指定，本轮计算冻结文件哈希，未重新访问上游仓库。目标覆盖 RVV VLEN=128/256/512、SEW32、LMUL4，VLMAX 分别为 16/32/64；不使用旧 VLEN128 结果代替新证明。

## 2. A 与 Bopt 的实质差异

1. **权重布局。** A 每组四通道依次读取 bias/k0/k1/k2，每块固定前进 4 floats；尾部仍按 packed4 读取。Bopt 使用 `vl=vsetvl_e32m4(c_rem)`，每块前进 `vl`。channels=1 时 A 读取位置为 0/4/8/12，Bopt 为 0/1/2/3；channels=4 布局恰好一致。不能把 harness 的动态重新打包悄悄当成同一输入。
2. **累加顺序与舍入。** A 明确使用 `vfmaq_f32`，不是 `vmlaq_f32`：`a0=FMA(i0,k0,bias)`，`p1=MUL(i1,k1)`，`a2=FMA(i2,k2,a0)`，最后 `ADD(a2,p1)`。Bopt 是按 tap0/tap1/tap2 顺序的三个 FMA。即使修好布局且全为有限数，也不能援引实数加法结合律证明相等。
3. **NaN clamp。** A 的 vmax/vmin 传播 NaN，Bopt 的 vfmax/vfmin 是 number-style；NaN accumulator 或 bound 有差异风险。没有 reinterpret、按 payload 选路或浮点转整数等读取 NaN 比特的操作。按 P-NaN 执行；payload 问题与可见 NaN/数值差异分开，不擅自扩展已暂停的 payload 专项调查。
4. **遍历与访存。** A 为 pixel 外循环、通道内循环；Bopt 为通道块外循环、pixel 软件流水内循环，预取下一 pixel 并在末尾 drain。两端 zero sentinel 都跳过 offset，Bopt 额外加 channel_idx。必须证明每个像素的表地址、offset 和 output_step 对齐，且所有实际读取有效。
5. **写入顺序。** 跨 pixel 输出若重叠，循环交换可能改变最终覆盖者。旧包允许某些重复输出地址，不能无审查复用这个域下的结论，也不能直接新增不重叠条件。先查调用路径的几何/步长约束。输入输出别名和预取顺序也须按真实有效内存契约审计。

原 harness 自述以 scalar gold 的三个顺序 FMA 检查 RVV，另按动态 vl 打包权重，且主要使用整数数据。它没有执行 A，不能证明 A↔Bopt；第二阶段必须直接运行冻结 A 与冻结 Bopt。

编译前提拟锁定 `-ffp-contract=off` 并由门禁检查，保留 A 的 MUL/ADD 分离；显式 vfmaq/vfmacc 仍为融合指令。采用 RNE，记录 NEON FPCR 的舍入、FZ/DN 等设置和 RVV frm，禁止以 fast-math/reassociation 消除上述差异。历史编译命令本轮未核实，不把拟定前提说成上游既有事实。

## 3. 反例候选与分诊顺序

均为源码分析候选，未在本轮执行或签发反例结果：

- **布局候选：** channels=1、width=1，offset/increment=0，独立有效行，i0=1、i1=i2=0；分配 16 个有效 packed4 权重，w[4]=2，其余 0，bounds=[-10,10]。按源码 A 输出 2、Bopt 输出 0。三种 VLEN 下 AVL=1 均取 vl=1；分配完整 padding，排除越界伪反例。
- **有限数顺序候选：** channels=4、width=1，各 lane 相同以排除布局问题；bias=2^24，i0=k0=0，i1=-2^24、k1=1，i2=k2=1，bounds=[-2^25,2^25]。RNE 下 A 先把 2^24+1 舍入回 2^24，再加 -2^24 得 0；Bopt 先相消得 0，再加 1 得 1。三种 VLEN 均 vl=4，无需 NaN 或非正规数。
- **NaN 候选：** channels=4、NaN bias、其余有限零乘积、有限 bounds，可隔离传播差异；复用旧包 accumulator/bound 反例思路，但必须用本轮原件重新复现。

先查固定 XNNPACK 调用配置、权重 pack/init、实际参数生成，区分共享字节布局与逻辑权重经不同 pack 的比较目标。动态重打包也不能消除第二个算术候选。只有来自调用者的充分依据才能提出 `[VEKTO-C-候选]`；合法输入上差异保留为原版主结果，再提出 `[VEKTO-V-候选]`。不自行决定新条件或修复策略。

## 4. 复用清单与不可继承部分

旧包根：`build/qcp-kernel-framework/verification/qcp/verified/f32-dwconv-minmax/`（以下路径相对此根）。

| 资产 | 复用方式 / 限制 |
|---|---|
| proof/coq/FmaModel.v | 复用单舍入 Flocq 定义、融合/分离舍入 witness 和特殊值引理；先桥接到统一库，不能继承旧 intrinsic 假设 |
| proof/coq/Model.v | 复用 NEON FMA/MUL/FMA/ADD 功能描述及观察关系的思路；旧 dw_rvv_lane 已包含修复，与原 Bopt 不一致，禁止直接套用 |
| proof/coq/MemoryModel.v、ProgramModel.v、NeonTailModel.v | 复用只读地址映射、packed4 索引、zero sentinel、尾部与覆盖顺序的方法；统一数组合同下需重新桥接和生成 VC |
| spec.c、NeonKernel* 证明 | 对照公开参数、64 位步长和 NEON 兼容改写经验；不直接复制旧合同或旧生成目标 |
| proof/original-counterexamples.json、proof/evidence/original-counterexamples/ | 仅复用布局与 NaN 测例构造；明确为历史归档，本轮未重跑 |
| W22 pkg-v3/proof/check.py、proof/lib/contract_eq.py | 复用空目录运行、完整命令/status、partial 非零退出、合同逐字比较及变异、B1/调用闭包、witness、difftest 和 C/QEMU 原件反例门禁结构 |

旧 NEON 相对 A 主要为 do→while 兼容改写；旧 RVV 已修 packed4 与 NaN。Bopt 的循环交换/流水、动态布局和三个顺序 FMA 都要重新建模。旧包 README 报告 487 个 C VC 字段，不能承诺低成本整体照搬。

估计可省去重复设计浮点 witness、packed4/尾部几何和门禁框架的工作，约节省相关准备工作 30–50%；这是经验估算，无受控对照，不作为已测成本收益。新的主要工作是统一库桥接、Bopt 的流水/循环不变量、反例原件运行和经批准变体的重新闭合。

## 5. 统一库覆盖与阻塞

已对 `intrinsics-v1/SHA256SUMS` 的 244 项逐项校验，无缺失或哈希差异。A 的 12 种 intrinsic 均有 qcpo 声明：vdupq_n、vld1q、vfmaq、vmulq、vaddq、vmaxq、vminq、vst1q、vget_low、vget_high、vst1、vst1_lane（均为相应 f32 形式）。

Bopt 的 vsetvl_e32m4、vle32/vse32_f32m4、vfmax/vfmin_vf_f32m4 及向量 copy 合同已存在；**vfmacc_vv_f32m4 在三个实例均缺少**。见 [REQUEST-INTRINSIC.md](REQUEST-INTRINSIC.md)。通用列表模型已存在，但不能自行实例化为包内合同。

当前库文件哈希（补库后需重新冻结，第二阶段写入 ledger）：

| 文件（相对 intrinsics-v1） | SHA256 |
|---|---|
| SHA256SUMS | cab8b7dd05cc94acfe1d63205c30a5a536ff4f2261dd3360aedd8e763c1138fd |
| neon/neon_contracts.h | a459b5ddedd456d135e80664137c99cdb639667bcaba6b722580b2e64592cb84 |
| rvv/rvv_contracts_vlen128.h | 92a0d7aa8b9d9b7e3e0d378acd314f21d4bda93b15e1e7ffeba3a9247c5d3f64 |
| rvv/rvv_contracts_vlen256.h | 3b15b6c80a1543e5204e8b4bc4264243f080af368bac16ce954019526b30133c |
| rvv/rvv_contracts_vlen512.h | 487f673a5d5bfe32c98622f7d1eafa764cfabda8cf90b7befd3bf09530137513 |

## 6. 第二阶段拟议步骤、成本与验收

前提：监督者审阅本计划并补库；当前不执行下列步骤。

1. 核对调用与 packing 证据，直接用原 A/Bopt 在 C/QEMU 复现布局、有限数累加和 NaN 候选；固定工具/环境/flags/输入哈希，覆盖三种 VLEN。预计 1–2 小时，环境不齐则记录阻塞。
2. 若反例可达，向监督者提交原版结果与最小修复方案。packed4、恢复 A 的算术 schedule、NaN 传播分开记录，保持优化结构是否可行需实测；不把标量重写当修复。任何 C 改写仅经钉住的 rvv_ptr_lower v1.15 规则；规则不能表达的语义修复或兼容补丁交监督者裁定，签字前不入包。
3. 获准后构建 pkg/ 的 impl/spec/proof/ledger，复用上述数学与门禁资产。布局和算术修复即使概念简单，完整流水程序 VC 预计仍需数小时至一天；不按“易”评级承诺两小时整核通过。超过两小时的单次完整运行写入 REPORT，由监督者执行。
4. 验收命令：`python3 proof/check.py --jobs 32 --run-dir <空目录>`。全闭包、三种 VLEN、合同逐字比较及变异、difftest 重跑、原版 C/QEMU 反例、完整 status/partial 非零退出、工具哈希、普通 helper 实体测试全部纳入。每个 coqc 有 timeout，单进程内存≤32 GiB，先查可用内存并协调 32 worker 聚合预算。
5. Print Assumptions 仅允许 STANDARD 白名单，禁止新增公理、Admitted 与 addr_of_arrow_field_inv；不以部分成功签发 rc=0。最终 REPORT 区分原版差异、修复变体、真实证明边界、性能未测与实际阻塞。

## 7. 需要监督者处理 / 本轮记录

- 补齐 m4 FMA 合同并更新库清单；审阅第一阶段计划后再授权第二阶段。
- 审阅比较对象的权重布局关系，以及合法输入上累加差异的处理政策；不以“标量 gold 已通过”替代 A。
- 若需工具缺失规则或人工补丁，按共同要求交预审/签字；本轮没有生成任何补丁。
- 本轮仅做阅读、源码/合同扫描与哈希核对，无 QCP/coqc 尝试、无 VC 失败重试、无性能运行。时间和 token 精确 usage 当前不可观测，标未知，不记为零。

停止依据：E1-COMMON 第一阶段“写完就停”，以及缺 intrinsic 时“写进 REQUEST-INTRINSIC.md，然后停下等监督者补库”。
