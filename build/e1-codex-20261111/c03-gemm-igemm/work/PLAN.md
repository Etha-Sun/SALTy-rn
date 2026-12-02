# c03 第一阶段：GEMM / IGEMM 复用评估与计划

日期：2026-11-11。状态：**第一阶段完成；第二阶段未启动，等待监督者审阅和统一库补齐。**

已完整阅读 `../BRIEF.md`、`../../E1-COMMON.zh-CN.md`，以及项目交接指定的 Introduction V2、实验设计、执行政策和 E1 配对计划；已查阅复用图、两份旧包的 README/repair/spec、共用模型、统一库裁定与设计、W22 pkg-v3 门禁模板。当前分支为 `vekto`。只在本 `work/` 写文件；未读取仓库工作树的 `kernels/target/*.c`，未更改任何 C、共享库或旧记录，未提交 git。

本轮只做静态阅读、token 差异检查和文件哈希核对，**没有运行 QCP、Coq、native 或 QEMU**。以下反例均为待执行的推断，历史成功记录不计入本轮结果。实际时间/token 由监督者事件流统计，本文件不估算已消耗 token。

## 1. 固定对象和证明边界

- A：`keaganchern/SALTy-rn@be16280c7812a7459c26c3ce82a47339a3d07718` 的 `kernels/source/<k>.c`，入口 `test_neon`。
- Bopt：`keaganchern/optimized-rvv-kernels@80feb4564cb470de301062109b6f89db672bdf9d` 的 `<k>.c`，入口 `test_rvv`。
- 本轮读取的是监督者提供的 `impl/` 快照；记录了下表 SHA256，尚未另外与上游 Git 对象进行字节身份复核。第二阶段身份门禁须完成该核对。
- RVV **VLEN=128/256/512 三种分别验证**，RNE、vstart=0、无 flush；NEON 为 AArch64，FPCR RN/FZ=0/DN=0/AH=0。不把固定三种 profile 扩称任意 VLEN。
- 默认输出观察沿用共同规则：数值相等或双方 NaN，±0 视为相等；NaN payload、符号和 FP flags 不在观察内。统一 intrinsic 模型和其差分仍遵守库的比特语义要求。
- 目标是完整 kernel 和真实 `equivalent` caller 在明确内存契约下的模块化部分正确性；独立终止性、ISA/编译器端到端对应不由此自动获得。

| 快照 | SHA256 |
|---|---|
| `impl/f32-gemm-minmax.A-neon.c` | `b8f827cb5936e5333a0144d793e541730bf3e33ca538d46d42c92f86b9751c61` |
| `impl/f32-gemm-minmax.Bopt-rvv.c` | `e1287e7debab605b7b07e1cafb79e5f7e07f31e808b216280c5c42b63ae2afa0` |
| `impl/f32-gemm-minmax.harness.c` | `425b0e5fdf2ba53c3a97179dbf250992d39dcb15867086a6a3f745f48266ff7c` |
| `impl/f32-igemm-minmax.A-neon.c` | `e7a1cb0fa88abfc4588d289781c03daf29832466fbdcc88861fc3f6cf2683b6a` |
| `impl/f32-igemm-minmax.Bopt-rvv.c` | `f467a594734604e23e8d101c0c0bdb6b4a2a2cd3e6a592e19f011e4bbd13c84b` |
| `impl/f32-igemm-minmax.harness.c` | `27853ad17f659aef843c3910b9d35e6aae81f3d9ac612bc9a5041ad84812f03b` |

## 2. A 与 Bopt 的差异

### GEMM

A 为 MR≤4、NR=8；用两个 NEON Q 寄存器表示每行的 8 列，K 主循环每次两步，最后处理一步。mr 不足 4 时行指针回退，clamp 为先 min(hi) 后 max(lo)，列尾按 4/2/1 存储。

Bopt（704 行）按 mr=1/2/3/4 分支；主循环一次处理两个 NR8 panel（16 列），LMUL=2、VL=8，K 展开为四步；剩余列改用 LMUL=4、VL=min(nc,8)。逐输出的 K/FMA 顺序从阅读上看保持，但需新证明，不能只凭该判断移用旧 VC。两侧使用相同固定 NR8 packed layout：每 panel 是 8 个 bias 后跟 K 组 8 个权重。Bopt 的 `pack_weights` 是恒等复制的真实 C helper。

VLEN128 下 e32m2 的 VLMAX=8，256/512 下分别为 16/32；请求 8 时都得到 8。e32m4 的容量分别为 16/32/64，请求不超过 8。当前固定块宽无需排除任一指定 profile，但完整寄存器长度和任意 tail 必须用统一库表示，不能沿用旧 8 槽表示冒充物理容量。

GEMM harness 已按固定 NR8 打包，并用 NR4 scalar gold 比较；数据主要是小整数、形状有限，不是 A↔Bopt 的完整差分证据。第二阶段直接执行 A 与 Bopt，并保留独立顺序 FMA oracle。

### IGEMM

A 为 MR=1、NR=8，按指针表 entry、再按 K 的顺序累加。`a0 != zero` 才加 a_offset；`a0 == zero` 时仍从该缓冲区读取并执行全部 FMA。

Bopt 一次处理 32 列（四个 NR8 panel）、再 16 列（两个 panel）、最后逐 NR8 尾块；全部 LMUL=4，K 展开为四步，预先广播 min/max 后使用向量 min/max。**遇到 `a0 == zero` 时跳过整个 entry 的 FMA，只推进权重。** 这项语义变化不能靠调整布局或复用旧修复消除。普通分支的输入偏移、entry 顺序、四路权重游标和列分组需新不变量。

IGEMM harness 当前用 `vsetvlmax_e32m4()` 作为权重 NR 和 cn_stride，而 Bopt 固定 NR=8（源码 `tile_stride = 8*(1+E*K)`）。三个 profile 的 VLMAX 是 16/32/64，均与 NR8 不同。新测试应从同一逻辑权重分别生成 gold NR4、A/Bopt NR8，A/Bopt 的 cn_stride 为 32 字节；原 harness 留存原样。不得手改 kernel 以迎合错误布局。Bopt 的原 `pack_weights` 恒等复制 body 也须覆盖。

### 旧 NEON 身份澄清

BRIEF 的提示称“旧 NEON 做过 NaN 钳位修复”。实际旧包 `impl/testNEON.c` 与本轮 A 的去注释 token 比较显示：

- GEMM：宏前导、外层 do→while，共 3 个差异块。
- IGEMM：两层 do→while 和回退 cast 内移除一个 restrict，共 5 个差异块。

两份旧 `repair.md` 均把 NaN 修复记在 **RVV** 侧，复用图也一致。计划据实际文件采用“旧 NEON 仅兼容改写”的判断，提请监督者校正提示。两侧仍须在新统一库下重新生成和证明，旧 NEON 证明不能直接算本次通过。

## 3. 反例候选与处理

| 候选 | 最小输入思路 | 静态预期与下一步 |
|---|---|---|
| 两核共有的 NaN clamp | mr=N=K=1、kc=4；普通输入 qNaN、bias=0、weight=1、lo=-1、hi=1；IGEMM 另设 E=1、ks=8，输入指针不等于 zero | A 保留 NaN；Bopt 的 minNumber/maxNumber 得 +1。复用历史见证，第二阶段必须在原 C/QEMU 上新复现，三种 VLEN 都跑。 |
| NaN bounds / 运算生成 NaN | lo 或 hi 为 NaN；以及 0×Inf、Inf 加相反无穷等 | 同属 P-NaN 问题，覆盖输入和运算产生的 NaN；不能仅排除显式 NaN 输入。 |
| IGEMM 跳过 zero entry | E=K=N=1，a[0]=zero，zero[0]=+0，weight=+Inf，bias=0，lo=-1、hi=1 | A 执行 0×Inf→NaN；Bopt 跳过 FMA 得 0。即使修好 clamp，跳过 FMA 的差异仍在。与普通 NaN clamp 分别保存见证。 |
| IGEMM zero 内容并非零 | a[0]=zero，zero[0]=1、weight=1、bias=0、bounds=[-2,2] | 在旧宽域 spec 下 A=1、Bopt=0 的有限值候选；是否属于 XNNPACK 合法调用须查 zero-buffer 初始化。不能未经调用链依据就加全零条件。 |

所有候选完整分配 NR8 panel 和所需输入/输出，保证地址、对齐、分离和活跃域合法；GEMM 可沿用旧四行分配作为见证，不能借额外分配掩盖正式契约缺口。

第二阶段先查固定版本 `benchmark/XNNPACK@867d5a34` 的调用路径、参数 init、zero-buffer 初始化与权重打包。不能把 harness 小整数数据当输入域。原始不等价作为主结果保留；NaN 按 P-NaN 已有决定处理为一类，有简单修复则提出独立 `[VEKTO-V-候选]`。真实调用支持的条件才记 `[VEKTO-C-候选]`，不得私自增加 finite-only、无 NaN 或无 Inf 条件。修复实现的生成仍受规则工具/人工审核流程约束，P-NaN 不等于授权手写 C 改动。

## 4. 复用清单

下表旧包路径统一相对于 `build/qcp-kernel-framework/verification/qcp/verified/`。

| 来源 | 可复用内容 | 必须重做的部分 |
|---|---|---|
| `f32-gemm-minmax/proof/coq/GemmSpec/FmaModel.v` | Flocq Bfma 单次 RNE、scalar/pair schedule、融合与拆分舍入见证 | 与统一库 `NeonLib` 的关系式 FMA、`RvvModel.rv_ffma` 建立观察桥接；补四步 schedule 引理。 |
| 同目录 `IntrinsicModel.v` | minNumber/NaN 传播区分、clamp 反例和顺序模型 | 作为功能层模型使用，证明与库函数在观察关系下对应；不能替代或重定义 intrinsic 合同，不能声称其 canonical NaN 是 NEON 精确位语义。 |
| GEMM `FullDomainRvv/{FullModel,FullState,MachineDomain,ActiveVector,RowValues}.v` | NR8 索引、任意 K/N、容量、输出状态和活动前缀论证 | m2/m4 两种容量、mr 分支、双 panel、四步 K 展开和新统一数组合同。 |
| GEMM `GemmRepair/*`、`F32Admission/Boundary.v`、`FullDomainConsequence/*` | NaN 观察传播、修复功能后果、公开/函数体接口后果证明方法 | 审核旧依赖、重建新 caller 与函数体合同连接，移除旧 shim 依赖。 |
| IGEMM `FloatIndirect/{ReadOnlyFloatPool,InputMapping,MatrixModel,PublicModel,ApiModel,ClampRepair}.v` | 重叠只读窗口、zero/offset 选择、entry×K flatten、packed NR8、输出关系 | 分组 4/2/1 panel、跳过 zero entry 的语义和可能修复；不能沿用对任意 zero 内容成立的旧 RVV 证明。 |
| 两旧包 `spec.c` 与策略/逐 VC 解法 | 契约几何、非空性、数组切分与比较器经验 | 新包按 v2 分离 spec/bridge；不能照搬旧 spec.c 中多个 helper body 的布局，也不能把旧 checked VC 当新结果。 |
| `w22-e3-f32qs8cvt/work/pkg-v3/proof/check.py`、`proof/lib/{contract_eq,scan_goal}.py`、witness/difftest 组织 | status、partial 非零返回、空 run-dir、调用闭包、B1 扫描、合同比较和变异检查 | 统一库直接引用、源身份、GEMM 形状和反例、资源限制。模板曾容忍 restrict 归一化，本包按最新要求仅空白归一化，签名和合同必须一致。模板禁止所有 exists 的旧检查也须改为允许库批准的紧关系/tail exists。 |

已新核对：GEMM 与 IGEMM 的 `GemmSpec/FmaModel.v` 完全相同，SHA256 `0ea0d05ea83bc1425551fc967f15f73cb2c5520df1a3abe63e6f2f6a78fc1153`；`IntrinsicModel.v` 亦相同，SHA256 `e5b2f63d72bff59dbba9c2049da42a3d659d1c0cb8e95c8031337bac5c93ea4a`。先做 GEMM 的统一库观察桥接，再给 IGEMM 共用。未对其他 gemm 包重做哈希核对。

复用收益预估（工作分解判断，非实测）：功能模型/布局层可保留约 50–70%，新工作主要在统一库接口和 Bopt 控制流；相对完全从零，整体人工准备或可节省约 30–50%。两核之间共用桥接另能避免重复实现，但不能据此减少任一整核证明或 profile。

## 5. 统一库覆盖与阻塞

按实际指针合同名 `qcpo_*`（NEON）和 `qcp_p_*`（RVV）核查，而非仅搜索原 intrinsic 名。两份 A 都有 13 种 intrinsic，库已覆盖 12 种；GEMM Bopt 有 12 种，已覆盖 11 种；IGEMM Bopt 有 8 种，已覆盖 4 种。RVV 在三个 VLEN 合同头中的覆盖一致。

确缺五项，详见 [REQUEST-INTRINSIC.md](REQUEST-INTRINSIC.md)：

1. `vdupq_lane_f32` → `qcpo_vdupq_lane_f32`（两份 A）。
2. `__riscv_vfmacc_vf_f32m4` → `qcp_p_vfmacc_vf_f32m4`（两份 Bopt）。
3. `__riscv_vfmin_vv_f32m4` → `qcp_p_vfmin_vv_f32m4`（IGEMM）。
4. `__riscv_vfmax_vv_f32m4` → `qcp_p_vfmax_vv_f32m4`（IGEMM）。
5. `__riscv_vsetvlmax_e32m4`（IGEMM）。

已有 m2 FMA、m4 标量 min/max 或 `_tu` max，不能当作缺失 intrinsic 的合同替代。即使语义看似简单，也不在包里补定义、写宏绕过或自行加工具规则。vsetvlmax 的 Clang builtin 在工具中被识别为纯调用，但库没有对应公开合同；需要监督者补库或给出已批准的适配依据。

本轮已将以下实际 SHA256 与库 `SHA256SUMS` **逐项核对相等**；这只是所读文件的身份核对，不是全库重验。第二阶段补库后重新固定版本和全部实际依赖。

| 统一库文件 | SHA256 |
|---|---|
| `neon/neon_contracts.h` | `a459b5ddedd456d135e80664137c99cdb639667bcaba6b722580b2e64592cb84` |
| `neon/NeonLib.v` | `b9bcf898b6e0b5d0d4148c2e21f2f8998beb9cfdfabf29949ffc2fea25101934` |
| `rvv/rvv_contracts_vlen128.h` | `92a0d7aa8b9d9b7e3e0d378acd314f21d4bda93b15e1e7ffeba3a9247c5d3f64` |
| `rvv/rvv_contracts_vlen256.h` | `3b15b6c80a1543e5204e8b4bc4264243f080af368bac16ce954019526b30133c` |
| `rvv/rvv_contracts_vlen512.h` | `487f673a5d5bfe32c98622f7d1eafa764cfabda8cf90b7befd3bf09530137513` |
| `rvv/RvvModel.v` | `ef16a7abdda37eefd889348cb4f38c2511091b48793dd481e157ba4bc1169594` |
| `rvv/RvvArray.v` | `0915a39c8d2ad50770f4d38483857bcd36c54cb67c68a14961221003f9b62f93` |

## 6. 审阅通过、补库完成后的实施顺序

1. 冻结源码和依赖 ledger；从原快照核身份，记录实际工具版本和配置 SHA。当前规则工具 SHA：`93fa15c972378864846e036f61509520cf56819d6cdc75ce3d3b3cc4380edaf7`；config.json：`40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`；config-neon-xc.json：`df022550459d936238843b8c981519476e0b7921cd89a7f2abfcff6cf224fab7`。本轮没有执行工具，不能宣称两核 lowering 已成功。
2. 先用原 A/Bopt 的小见证在 C/QEMU 复现候选差异，再核实调用链；为反例、条件或变体保留独立身份。先解决 NR8 测试布局，避免把 harness 错误归到 Bopt。
3. GEMM 先建立统一库到功能模型的观察桥接，用小块诊断 m2/m4、copy、FMA 别名和数组切分。`vsetvl` 的 vf 为全称参数，With/where 和 `vsl_ok` 逐 profile 接入，不用 Parameter/Axiom 固定它。
4. 仅通过批准规则工具生成实现视图；NEON 使用 `--isa neon --preprocessed --config .../config-neon-xc.json`。源码只加证明注释；token 门禁核对工具输出。旧 do→while 补丁不直接移入新包；若触发 QCP 崩溃且规则不支持，保存最小证据，走监督者预审/用户签字的人工兼容流程，签字前不进完成包。
5. 重建 GEMM 全部 mr 分支、16 列主循环、NR8 尾部及任意 K/N 的证明，然后共享桥接到 IGEMM，重建 32/16/8 列和间接访问证明。新契约必须显式处理步长、容量、alias 和 restrict。旧 GEMM 的 a_stride=kc、cm_stride=4N、cn_stride=32 与四行分配是旧 mapper 范围，不能未经输入域审计就称为所有合法 stride 的一般结论；不以复用方便添加新限制。
6. 建立 `pkg/` 的 impl/spec/proof/ledger 分离结构，统一库以路径和 SHA 引用。检查所有普通 helper 的函数体；实际使用 `pack_weights` 时执行原 body 并与合同核对。若通过批准的 entry call-graph 剪枝移除未调用 helper，应留裁剪证据，不把未证明的 helper 注册成 intrinsic。
7. 完整门禁包含：所有调用闭包、非空性见证、函数体/bridge/spec 合同逐字一致（仅空白归一化）与变异负控、B1 扫描、全部 VC 和 STANDARD 假设核查、禁用 `addr_of_arrow_field_inv`、重新执行 intrinsic difftest 和原版反例、三 profile、新鲜 Coq 数据、工具固定、`-ffp-contract=off` 等编译前提、完整 status 命令行。partial 运行绝不 rc=0。禁止 fast-math 等改变数值前提的编译配置。
8. 最终从空运行目录执行 `python3 proof/check.py --jobs 32 --run-dir <空目录>`；只有完整 rc=0 才报告该包通过，并写 `REPORT.md`，分开记录原版不等价与变体等价、条件依据、重试、时间/token 和未测性能。

## 7. 工作量与停止条件

补库和审阅等待不计入以下粗估：GEMM 模型迁移/控制流证明约 4–8 小时；IGEMM 增量约 3–6 小时；首次整核全依赖和三 profile 重放可能各超过 2 小时。估计可信度有限，统一数组接口和 QCP VC 规模可能主导成本。超过 2 小时的完整运行须在第二阶段准备好具体命令、有限预算和日志入口后交监督者执行，不在本 worker 中无期限跑。

新批量始终配置 `--jobs 32`，先核可用内存和共享池；普通 coqc 可按 16 GiB、每进程最高 32 GiB、有限 timeout≤7200s。32×16 GiB 为 512 GiB 聚合预算，资源不足交监督者协调，不静默降低 jobs。先小块诊断，整核 QCP 也有有限预算；同 VC 连续失败三次换方法或报告，保留失败日志。

**需要监督者处理：**

- 审阅本计划后再授权第二阶段；这是 `E1-COMMON.zh-CN.md` 明确规定的阶段边界。
- 补齐上述五项统一库 intrinsic（含三个 RVV profile、差分与新的 SHA256SUMS），按硬规则缺库即停。
- 确认旧 NEON 提示的校正；NaN 修复实际在旧 RVV。
- 审阅后续 zero 跳过分支的可达性证据与修复/条件候选，不自动接受“zero 全零且权重有限”。
- 长重放时协调共享资源；任何未被批准规则支持的源码修复另走规定流程。

重试记录：本阶段无证明尝试、无失败 VC、无后台验证任务。已交付 PLAN 与 intrinsic 请求，按第一阶段要求到此停止。
