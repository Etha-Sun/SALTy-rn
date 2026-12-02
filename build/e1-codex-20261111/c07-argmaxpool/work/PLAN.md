# c07 f32-argmaxpool：第一阶段复用评估与计划

日期：2026-11-11。状态：**第一阶段完成，等待监督者审核；尚未运行 QCP、Coq 或原版 C/QEMU 反例。**

遵循 `../BRIEF.md`、`../../E1-COMMON.zh-CN.md`。后者规定“第一阶段……写 work/PLAN.md……写完就停”。本轮只做只读调查和计划交付，不创建证明包、不改 C、不提交 Git。当前分支为 `vekto`，仓库有其他任务的未提交修改，全部保留。未读取工作树 `kernels/target/*.c`。

## 1. 目标与身份

目标是原始 A 与最终 Bopt 的 C 层等价性；若存在真实差异，原版不等价保留为主结果，再审查条件或修复变体。不能继承旧包的整核结论。

| 对象 | 来源 | 本地文件 SHA256 |
|---|---|---|
| A | `keaganchern/SALTy-rn@be16280c7`，`kernels/source/f32-argmaxpool.c`；入口 `test_neon` | `e1038b6c59a957e8d3faa014eef580b87ae4e79baf59c7a68bff4cdf8e0b1fa5` |
| Bopt | `keaganchern/optimized-rvv-kernels@80feb4564`，`f32-argmaxpool.c`；入口 `test_rvv` | `d3ee2c0205a6bc3680e03b79fbf00dfa969677bdd6bfcfe6da7be5ff5d51a09f` |
| 历史 harness | 本任务冻结的 `impl/f32-argmaxpool.harness.c` | `361ffcf78dfa0439b5375328181e0b392c517458124591013612632acdb37dad` |

A 的 Git blob 为 `26da932884a2c38688bcb9235cb4731484f36399`，且 SHA256 与旧包 `proof/repair.json` 的原始 NEON 一致。Bopt 的 Git blob 为 `6111048b2807c087e42c029ed0470ccb5d84dc42`，与 `research/project-plan-20261102/KEAGAN-FINAL-SOURCE-INVENTORY.json` 一致。这里的提交来源沿用任务冻结身份，未重新拉取上游。

配置：AArch64 NEON；RVV XLEN64、SEW32、LMUL8，VLEN **128/256/512**，对应 VLMAX **32/64/128**。`vsetvl` 使用统一库的全称函数参数 `vf` 和三段关系，不能固定为 `min`；inactive lane 不约束为零。输出拟保留旧包的精确 binary32 位与 uint32 索引观察，包括 payload、符号零、首个最大值和索引模 2^32 语义，最终由监督者审查，不能自行放宽。

## 2. A 与 Bopt 的实质差异

| 项目 | A | Bopt | 后果 |
|---|---|---|---|
| 遍历顺序 | 每九个池元素一轮，再扫全部通道；四 lane 固定宽度 | 每个 RVV 通道块扫完全部池元素；内层展开两次并剥离最后一次 | 旧九路 RVV C 证明不适用；需连接线性 fold 与九路 fold |
| 值更新 | `vcgtq_f32` 后 `vbslq_f32`，只在严格大于时取候选 | `vmfgt` 更新索引，`vfmax` 独立更新值 | NaN、混合符号零可能造成值/索引不一致 |
| 池计数 | A:33 `int k=(int)pooling_elements`，每轮减 9 | B:64 `int k=(int)pooling_elements-1` | 同有窄化，但边界行为不同；B 在转换结果为 INT_MIN 时另有有符号减法溢出 |
| 尾部 | 输入尾块仍全载四 lane；第二轮起全载四 lane 旧输出/索引 | 只载入、存储 active VL | A 的输入 padding 与旧输出未初始化/越界读取须分别处理 |
| 访存次序 | 多轮写回并读取 output/index | 每个通道块只写最终结果 | 需要核查别名、跨像素重叠和 frame；不能为简化证明私加不重叠条件 |
| 像素推进 | 字节型 input/output/index increment，input_offset 累加 stride | 相同接口与推进表达式 | 可复用旧地址/写入轨迹模型，但须重新连接实际 C |

harness 只比较 Bopt 与 scalar，使用 `PIXELS=3, POOL=18, CHANNELS=13`，数据有限且没有 NaN；它没有调用 A。其“RVV asserts pooling_elements > 9”及 m1 注释与当前 Bopt 不符，因此只复用数据布局和调用方式，不将注释或一次 PASS 当作输入契约。

## 3. L1 初判与待复现反例

本节均为**静态推导或历史证据**，不是本次已复现结论。

1. **首元素 NaN（优先）**：`output_pixels=1, pooling_elements=2, channels=4`，每通道两行分别为 `0x7fc12345`、`0x3f800000`，分配符合输入尾读要求的 padding。预计 A 输出原 NaN 位、index=0；Bopt 输出 1.0、index=0。选择四通道避免 A 的输出尾读问题，VL 在三种 VLEN 下都恰为 4。扩展 K=3、4、9、10、18 检查展开、剥离与多轮。
2. **符号零（独立于 NaN）**：同样 K=2、C=4，两行依次 -0、+0。严格比较为假，预计 A 保留 -0，Bopt 的 vfmax 取 +0，均 index=0。精确位观察可区分；不能仅因数值相等而放宽 spec。
3. **大计数**：旧 `proof/original-counterexamples.json` 在 K=2^31 记录的是旧两侧“相等但都算错”，不能当成 E1 A≠Bopt。当前 Bopt 在 K=2^31 的 `INT_MIN-1` 有 UB，不能据此推导稳定输出。拟另用 K=2^31+1：常见目标转换为 -2147483647，B 的减一不溢出；A 跳过全部处理，B 初始化首行后跳过内循环。给输出不同于首行的初值可产生差异。转换语义必须钉住目标编译器；完整合法表需超过 16 GiB，先用小反例，不在第一阶段申请大内存运行。
4. **A 的尾部内存错误**：K=10、C=1/2/3，第二轮 A:149–151 对上一轮只写过 active 通道的 output/index 全载四 lane。最小容量会越界，有 padding 也未必已初始化；用边界检查/未初始化读取诊断，不能把 UB 的任意输出包装成位值反例。输入尾读 A:137–145 是另外一项 padding 义务。

L1 已查固定 XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb` 的真实调用路径：

- `src/configs/argmaxpool-config.c:27–56` 设置 tile=9，并选择 NEON/RVV 实现；没有要求池大小必须 >9。
- `src/operators/argmax-pooling-nhwc.c:35–79` 接收 uint32 池高/宽，只拒绝其 uint32 乘积为零；没有 `pooling_elements <= INT_MAX` 检查。reshape 的 `:207–245` 用 size_t 重新求池大小。大计数不能仅凭“实际很大”排除，完整可达性仍要核查分配、indirection 和目标环境。
- reshape `:175–199` 允许 channels=1/2/3，只要求正通道及 stride>=channels。setup `:300–370` 直接保存输入/输出指针并建立 indirection，没有逐值排除 NaN、混合符号零或初始化输出 padding。
- `src/operator-run.c:987–1005` 直接把 pooling_size、channels、指针表等传给 ukernel，input_pixel_stride=0。K=2 可用无 padding 的 1×2 池、1×2 输入、C=4 构造；setup 使用 `xnn_indirection_init_maxpool2d`，第二阶段应核实其元素顺序并保存完整证据。

初判：没有依据采用 no-NaN、无混合零、C%4=0 或 K<=INT_MAX 作为公开调用者保证；本轮**不增加任何 `[VEKTO-C-候选]` 条件**。预计优先走 `[VEKTO-V-候选]`：B 用同一严格比较掩码选择值和索引，恢复 A 的位语义；A 的计数/尾读错误分别提出修复，不能静默搬入旧补丁。所有修复目前只是建议，必须由批准的规则工具支持，不能手改 C。

## 4. 可复用资产与不能复用的结论

旧包根：`build/qcp-kernel-framework/verification/qcp/verified/f32-argmaxpool/`。

| 资产 | 拟复用内容 | 必须重做 |
|---|---|---|
| `proof/coq/Model.v` | `ap_step`、`ap_scan`、严格比较、并列保留、u32 回绕、fold 拼接引理 | 与统一库 Z 位 lane 建立视图桥；不复制旧 intrinsic 合同 |
| `MemoryModel.v`、`APOptionalMemoryModel.v`、`APProgramModel.v`、相关 Facts | 只读共享映射、重复行、可选未初始化输出、地址推进和先后写入 | 不把修复版 active-tail 安全性套给原始 A；审查跨像素/别名条件 |
| `APProgramObservation.v` | 写入轨迹对应、最后一次写与未写 frame，如 `apo_written_slots`、`apo_unwritten_frame` | 由新 C 证明导出轨迹；公开入口本身不能替代 provider 证明 |
| `APKernelModel.v`、`public_spec.c`、`PUBLIC_CALLER.zh-CN.md` | 参数包装、可审查的公开调用者结构和非空性思路 | 旧 side=false 是九路严格选择 RVV，不是当前 Bopt 的线性 vfmax |
| `IntrinsicSemantics.v` | 比较/选择与 fold 的数学桥思路 | 不导入旧自定义 intrinsic 作为规范；固定 32 的 VL 引理须参数化并接统一库 |
| `proof/repair*.patch`、`repair.json`、`original-counterexamples.json`、native oracle | 计数、尾读根因及位级测试设计 | 原件与 Bopt 不同；手工重构不能搬进新包；反例必须本次重跑 |

旧 `proof/status.json` 声称修复版本 proved/whole_kernel_verified=true，而 `PUBLIC_CALLER.zh-CN.md` 仍写主核未闭合，属于不同阶段的历史记录。本轮不裁定历史整体证书，只记录二者措辞不一致；都不授予当前 E1 证明信用。复用图评级 low 合理，旧 RVV 与当前七种数据 intrinsic 的交集为 0/7（不含 vsetvl），不是统一库当前覆盖率。

结构模板采用 `build/e2e3-workers-20261106/w22-e3-f32qs8cvt/work/pkg-v3/`：复用 `proof/check.py` 的状态/partial、合同相等+变异检查、B1 扫描、witness、调用闭包和反例重跑结构，以及 ledger 的编译环境/命令/来源记录方式。**不复制其私有旧合同、v1.14 工具或量化特定 spec**。根据当前要求，合同比较只归一化空白；模板的 restrict 例外不能无审查继承。

预估复用可省去地址/内存/fold 基础模型从零设计与门禁框架搭建，约 1–2 人日的设计工作（主观规划估计，非受控实验结果）；实际 C VC 和统一库对接复用率低，不能给出可信整体节省百分比。

## 5. 统一库检查与阻塞

必用只读 `build/e2e3-workers-20261106/intrinsics-v1/`，已读裁定 1–20 及更新、NEON/RVV 设计相关部分，并核对以下十个文件与 `SHA256SUMS` 一致：NEON contracts/types/NeonLib/NeonLibFacts，RVV 三个 VLEN contracts/RvvModel/RvvArray/RvvNan。

按实际 `qcpo_`/`qcp_p_` 名称检查（不能以原生名称精确搜索产生假缺失）：

- A 17 种 intrinsic：已有 8 种，缺 **9** 种。
- Bopt 8 种（含 vsetvl）：已有 vsetvl 和 f32m8 load，缺 **6** 种；128/256/512 三份头文件相同缺口。
- RVV 三份头还缺 `vuint32m8_t`、`vbool4_t`，以及新类型所需的规则生成拷贝支持待统一补齐。已有 `_tu` vfmax 不等于 Bopt 的无后缀版本，不能自行换用。
- `vst1_lane_u32` 已有 byte-view 合同，属于已覆盖，后续需与 uint32 输出所有权做视图桥；不另造合同。

详表与语义建议见 **`REQUEST-INTRINSIC.md`**。这是硬阻塞，按共同要求停下等监督者补库；本轮没有自己定义任何 intrinsic 合同。

工具另有独立阻塞：BRIEF 已报告 v1.15 拒绝 A；`tools/rvv_ptr_lower/README.zh-CN.md` 的 R23b 明确拒绝三目内 `*p++`，对应 A:36–43。推荐监督者扩展有审核的条件求值规则（只在原分支求值并更新 id），不要复制旧包手工 `ap_read_table` 重构。若以后发生 QCP 崩溃，只能按共同要求走人工审核兼容改写流程，不能据此预先改 C。本轮未重跑拒绝测试。

当前工具身份：v1.15.0；`rvv_ptr_lower.py` SHA256 `93fa15c972378864846e036f61509520cf56819d6cdc75ce3d3b3cc4380edaf7`；`config.json` `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`；`config-neon-xc.json` `df022550459d936238843b8c981519476e0b7921cd89a7f2abfcff6cf224fab7`。第二阶段复制批准版本时必须重新钉住哈希。

## 6. 审核后执行顺序和工作量

1. 先由监督者审核本 PLAN、补齐统一库和 A 的规则支持，明确计数/尾读修复的批准路径；原始快照保持不变。
2. 小规模 L1/L2：原版 A/Bopt 在真实 intrinsic 的 AArch64/RVV QEMU 上重现 NaN、零差异，记录编译器、命令、输入输出位和三 VLEN。先保留原版反例，再审查最小变体；此步骤不能用数组仿真代替原版 ISA 复现。
3. 在 `pkg/` 搭 v3 结构：`impl/`、`spec.c`、`spec/observation.v`、`proof/bridge/`、`proof/lowered/`、`ledger.json`；合同只引用钉住的统一库。桥接旧 fold/内存引理与位 lane 库；不写新公理。
4. 小预算 QCP 单元检查先于整核；全部生成 goal 做 B1 扫描，再证明调用闭包及 C 主体、共同 spec 和非空 witness。所有普通 helper 的实际函数体须证明且参加 difftest。三 VLEN 都要完成。
5. 完整门禁检查合同逐字一致与变异负控、difftest 现场重跑、原版反例现场重跑、工具/源码/库哈希、编译前提（含 `-ffp-contract=off`）、完整 `VC_Correct` 和 STANDARD 假设；禁用 `addr_of_arrow_field_inv`。status 保存完整命令和 partial，部分运行不得 rc=0。

后续验收命令（**本轮没有运行；预计超过两小时的整核运行交监督者**）：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir <全新空目录>
```

所有新批次配置 jobs=32，每个 coqc 用有限 timeout（小检查先 <=900s，完整至多7200s），地址空间不超过32 GiB；先检查共享可用内存，按32进程的总预算协调，不能静默降 jobs。不会覆盖旧包历史结果。

工作量是规划估计：L1 小反例与合法性补证约0.5–1小时；库/规则/修复审批耗时未知；基础桥和门禁适配约2–4小时；整核 VC 与三 VLEN 重放至少数小时，可能超过1工作日。超过2小时的完整任务按要求交监督者，无新方法时同一 VC 连续失败三次记录后停止该路线。

## 7. 需监督者处理

- 补 `REQUEST-INTRINSIC.md` 的9+6合同与RVV类型/支持，发布新库校验和与差分证据。
- A 三目副作用需要批准规则；计数/尾读的语义修复及 B 的严格选择变体需要明确批准工具路径。原目标与各变体分别记账，不默许手改。
- 审核精确位观察与上面 L1 初判；目前没有足够依据新增排除合法输入的条件。
- 审完第一阶段后再授权第二阶段。当前结论仅为“计划就绪、存在共享库/规则阻塞”，不是整核等价或已复现反例。

本轮未运行验证器，无 VC 重试；时间/token由监督者事件流统计，此处不可观测，不填零。性能未测。
