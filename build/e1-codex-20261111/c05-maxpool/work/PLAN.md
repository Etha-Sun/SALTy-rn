# E1 f32-maxpool：第一阶段复用评估与计划

日期：2026-11-11。状态：**第一阶段完成；工具与统一库阻塞，停止等待监督者审阅。没有开始第二阶段，没有整核等价性结论。**

已完整读取本任务 `../BRIEF.md` 和 `../../E1-COMMON.zh-CN.md`；另按交接阅读 Introduction V2、实验设计、执行规范、E1 配对与复用图，检查 A/Bopt、旧包模型/修复记录和 W22/W14 模板。当前分支 `vekto`；保留既有本地修改，不提交 git，不读本地 `kernels/target/`。

## 1. 固定对象与目标

| 对象 | 来源 | 当前文件 SHA256 |
| --- | --- | --- |
| A | `keaganchern/SALTy-rn@be16280c7`，`kernels/source/f32-maxpool.c` | `c90b55eac3dd217b87d0a05a10b1335852a6922e41d8b622fb0eb06c13ad42f5` |
| Bopt | `keaganchern/optimized-rvv-kernels@80feb4564`，`f32-maxpool.c` | `e967c8904dfa8532069787c849181713a93e3a0f1c9ff62dd200d71ecd1392ca` |

两份输入保留在 `impl/`。A 的哈希与旧包 `proof/original-counterexamples.json` 的 NEON 原件一致；Bopt 不能继承旧 RVV 结果。目标覆盖 RVV **VLEN 128/256/512**，SEW32/LMUL8，VLMAX 分别 32/64/128。初始观察沿用旧 maxpool 的精确 binary32 位模式、所有实际写入地址与未写 frame；不得以 NaN 合并或忽略正负零获得通过。

## 2. A 与 Bopt 的实际差异

- A 每次九个输入组成固定 max 树；不足九项时复用当前组第一个指针。第一轮 `max(lo)` 再 `min(hi)`；后续读取先前 output，先与新组 max，再 `min(hi)`。尾部仍读取四个 float，只写 1–3 个有效通道。
- Bopt 按运行时 VL 切通道，以第一个输入初始化，四次展开的线性 `vfmax.vv` 遍历剩余 kernel 项，最后一次性 clamp/store。没有逐九项树、没有中途 output 读写，也没有 NaN 恢复。
- A 的后续计数是 `int k = (int) kernel_elements - 9`；Bopt 是 `size_t k`。A 的截断和有符号溢出需要独立审计，不能直接套旧包已修复的 64 位计数证明。
- 两侧像素级 input/output byte increment 与 input_offset 更新形式相近；Bopt 合并了 input_offset 和通道字节偏移。需证明有效地址、不溢出和步长对应，而非仅比较最终数值表达式。
- A 中途写 output，而 Bopt 延迟 store。若 output 与输入数据/指针表重叠，两者的访存轨迹可能有实质区别；必须查调用者和既有 geometry，不能自行加入无别名前提。两个源码的 params 均带 restrict。
- 原 harness 比较标量 gold 与 RVV，排除 NaN，注释还描述较早 RVV 的九项处理，不是当前 A↔Bopt 的验证证据。第二阶段须执行这两份真实原函数体，保留原 harness 作为来源材料。

## 3. 第一优先阻塞：R23 三目条件内后置自增

已读取历史工具记录：

`build/e2e3-workers-20261106/w05-tool-v15/work/regress/out-v115/neon/f32-maxpool/f32-maxpool.lowering.json`

其中 `tool = rvv_ptr_lower 1.15.0`，唯一拒绝为：

> R23: the dereference is nested in a ConditionalOperator (conditionally or not-simply evaluated)

对应 A 的 `const float* i1 = 1 < kernel_elements ? *i++ : i0;` 等首轮八处、后续八处条件读。当前工具 `check_path` 也明确拒绝 `ConditionalOperator`；README v1.13 已记 maxpool/argmaxpool 仍被拒绝。**这是已存在记录的检查，没有声称本轮重新运行 lowering。**

需要保留条件求值的规则扩展，详见 [REQUEST-RULE.md](REQUEST-RULE.md)。不能把 `i += 1` 无条件移到语句后，也不能沿用旧包人工 table-reader 改写或切换配置绕开拒绝。交监督者安排工具实现和审查；本轮不修改工具、不生成改写 C。

## 4. 统一合同库覆盖

检查 `build/e2e3-workers-20261106/intrinsics-v1/` 的实际合同头，已核对相关核心文件与 `SHA256SUMS` 一致；具体哈希保存在 [phase1-audit.json](phase1-audit.json)。

| 侧别 | 已存在 | 缺失 |
| --- | --- | --- |
| NEON | A 的全部九种：vdupq_n、vld1q、vmaxq、vminq、vget_low、vget_high、vst1q、vst1、vst1_lane（均 f32） | 本轮未发现 |
| RVV | `__riscv_vsetvl_e32m8`（保留原名）、`qcp_p_vle32_v_f32m8`、`qcp_p_copy_vfloat32m8_t` | `qcp_p_vfmax_vv_f32m8`、`qcp_p_vfmax_vf_f32m8`、`qcp_p_vfmin_vf_f32m8`、`qcp_p_vse32_v_f32m8` |

三种 VLEN 下四个缺项均不存在。已有 `vfmax_vv_f32m8_tu` 是别名受限的原地累加形式，不能替代原版无 `_tu` intrinsic。已写 [REQUEST-INTRINSIC.md](REQUEST-INTRINSIC.md)；须由监督者补统一库后继续，不在包内自定义合同。

库采用无符号 bit lane、一般 load、精确活动长度 undef→full store、任意 inactive tail。vsetvl 的 `vf` 是全称量化参数，满足 `vsl_ok`，不能作为新公理；需要调用处 `where vf = vf`。数组切分与 full→undef 视图放在证明层，遵守裁定 1–20 及其更新。

## 5. 可能的反例与裁定路径

以下是**旧证据或源码推断**，均未在本轮当前原版 A/Bopt 的 C/QEMU 上新复现：

1. **NaN 与数值不等（首要）**：P=1、K=2、C=1，两行有效值 `0x7fc12345`、`0x3f800000`，可读行各补足四个 float，lo=-Inf、hi=+Inf。旧包同一 A 原件记录 A 得前者、旧 RVV 得后者；Bopt 的 suppressing max/clamp 预计同样给 1。此例连“同为 NaN”观察也不成立。
2. **NaN payload/树优先级**：旧包 K=9、两个不同 quiet NaN 的记录说明仅逐操作恢复 NaN、却保留线性顺序仍可能不同。若需修复，必须解决树/分组/previous-pass 优先级，不能只包装最终 clamp。
3. **NaN bounds**：Bopt `vfmax/vfmin` 可能抑制 NaN bounds，A 传播。是否由 init/API 排除，必须查固定 XNNPACK；本阶段不加条件。
4. **大 K**：旧记录 K=2147483648 只复现孤立算术前缀的 signed overflow，**不是合法完整大-K kernel 差分**。还需分析截断后跳过后续 pass，以及两侧地址/计数范围。UB 的输入不能直接报告为已定义输出之间的反例。
5. **K=0、±0、Inf、subnormal、尾读、别名与步长**：作为域审计和回归边界。旧 spec 保留 K=0 的首读/fallback；Bopt 也总读第一个指针。未经调用路径依据，不加入 K>0、禁止 NaN或小 K 条件。

第二阶段先查固定 `benchmark/XNNPACK@867d5a34` 的 operator/config/init/indirection/compute 链，入口包括 `src/operators/max-pooling-nhwc.c`（context 的 `.input_increment` 与 `.ukernel`）。只有证明真实调用满足时，才能提出 `[VEKTO-C-候选]`；可达差异保留原版不等价为主结果，另提 `[VEKTO-V-候选]` 修复。NaN 类按 P-NaN 处理，payload 优先级可能使修复不简单，交监督者决定后续范围。任何运行源码修复还须符合 E1 的规则工具限制，不能从旧授权推定本轮可手改。

## 6. 复用清单与必须重做的部分

路径以旧 `build/qcp-kernel-framework/verification/qcp/verified/f32-maxpool/` 为根：

| 资产 | 复用方式与边界 |
| --- | --- |
| `proof/coq/Model.v`、`Bits.v`、`BitRangeFacts.v`、`NanFacts.v` | 复用精确位、NaN 优先级、九输入树；先证明与统一 NeonLib/RvvModel 函数对应，旧 intrinsic 合同不复制。 |
| `MemoryModel.v`、`KernelState.v`、`ProgramModel.v`、`StateObservation.v`、`TraceLookup.v` | 复用指针表、输出 map、全 written/frame 思路；核对实际初始别名条件和 Bopt 的单次 store。旧共同 spec 绑定修复版，不能原样当新结论。 |
| `CountFacts.v`、`PassFacts.v`、`NeonLoop*Facts.v` | 原理与局部引理候选；guarded uint64、固定 32-lane、旧局部变量布局等前提需拆开，不能用于未修复 A 而不说明。 |
| `proof/original-counterexamples.json`、`repair.json`、`repair.patch` | 反例种子与历史解释；不把旧补丁应用到本轮源码。 |
| W22 `pkg-v3/proof/check.py`、`proof/lib/contract_eq.py`、`scan_goal.py`、见证/差分组织 | 主门禁模板：合同逐字比对与变异、B1、每个 body 的 VC_Correct、fresh difftest、partial 非零；删除其 kernel 专用条件，合同改为引用统一库。 |
| W14 `pkg-v3` 的 RVV 数组/三 VLEN/vsetvl 与 final check 组织 | 辅助结构模板；保留统一库当前 vf 约定，不继承旧包合同。 |

必须新写：Bopt 的展开线性 fold 与通道不变量、三 VLEN 对应、两侧输出关系/反例证据、原版 C/QEMU harness、新门禁依赖绑定。旧 RVV 是经 NaN/树修复的另一实现，不移植其整核成功状态。

估计可节省约 30–50% 的模型/内存/门禁搭建工作，属主观工程估计，无受控对照；对新 VC 数量和实际验证时间暂无测量，不宣称同比节省。

## 7. 解除阻塞后的顺序和工作量

1. 监督者先安排 R23 规则扩展及统一库四项补全，冻结新版本、配置、差分记录和 sha256；再审本计划进入第二阶段。
2. 小规模重新 lowering，审计原版 A/Bopt 身份、函数调用闭包、64 位整数模型与预处理 params 布局。先定位前端问题，不运行旧大包全重放。
3. 在原版函数体上复现最小反例，NEON 与 RVV 128/256/512 全覆盖；按 L1–L3 审计 caller 和 init。建议先交付可复现的原版差异，再估算修复证明。
4. 经审阅的条件/变体若获准，复用上表数学与内存引理，补 Bopt fold 证明和所有实际 C body。测试覆盖 K=0/1/2/8/9/10/17/18/25、C=1/2/3/4 与各 VLMAX 邻域、多像素、偏移/步长、NaN/零/边界。
5. 最终 `pkg/` 采用 impl/spec/proof/ledger 分离；从空目录执行 `python3 proof/check.py --jobs 32 --run-dir <空目录>`。门禁要求六条全部落实；pin 工具/合同/环境，检查 `-ffp-contract=off` 等编译前提、全闭包、白名单、非空见证与所有写地址。原版反例与修复结果分开登记，partial 不得 rc=0。

粗估：公共依赖就绪后，复现与域审计约 1–2 小时；新整核证明、变体与全门禁预计超过 2 小时，暂估 1–3 工作日且可能受前端/修复裁定影响。这不是完成承诺。按共同要求，长完整运行应由监督者安排；本轮没有可运行的新包，因此不编造已就绪的 full-check 命令或成功状态。未来保持 jobs=32、每 coqc timeout≤7200s 且≤32GiB，先协调共享总预算，不自行降并发。

## 8. 本轮记录与停点

- 本轮只做只读检查、哈希/合同覆盖检查和文档产出；未运行 lowering、QCP、Coq、编译器或 QEMU，没有证明重试。
- 保留历史拒绝原文及来源哈希于 `phase1-audit.json`；本轮没有覆盖历史 status/log。
- 两次读取/检索定位做了修正：入口文件位于仓库根而非 worker；忽略目录中的工具回归产物须用 `rg --files -uu`。均非证明失败。
- 时间/token 由 worker 外层 `../runs/run01/` 原始事件记录；本轮结束前完整 usage 未可用，不填零、不估算额度百分比。
- **需要监督者：** 工具 R23 新规则、统一库四项补全、本计划审阅；随后才裁定真实输入条件与修复范围。依 `E1-COMMON` 的“第一阶段……写完就停”在此停止。
