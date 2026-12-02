# C-017 接手结论（2026-11-12，当前有效）

**原版 A 与原版 Bopt 在 [VEKTO-C-017] 下仍不等价。按最新交接第 3 条，停止等价证明并交监督者；不修改 kernel。**

已完整读取 HANDOFF-NAN-C017.md、E1-COMMON.zh-CN.md（含最后三节）、BRIEF.md、前任完整 REPORT 和 FIX-AUDIT-20261112.zh-CN.md。实际分支为 `vekto`；保留其他目录的本地修改。下方所有 Bfix“已授权”“继续证明”及修复建议均为历史，已被本节和最新审计撤销。

## 本轮复核与证据

重新执行 `python3 cex/run.py runs/c017-original-01`，实际 rc=3；
`runs/c017-original-01/status.json` 记录完整编译/执行命令、源哈希和输出。
这是原版 C/QEMU 反例重放，不是完整等价门禁，未报告 rc=0。
未使用 Bfix 或新 intrinsic 合同；本次没有运行任何 Coq 批次。

有限值用例：H=1、W=3、input_width=12 字节、padding_top=1；
input=[1,-16777216,0]，其余可读存储及 zero 行均 +0；
weights=[16777216,0,0,0,1,1,0,0,0,0]；clamp=[-1073741824,1073741824]。
全部浮点输入和参数均有限，因此满足 [VEKTO-C-017]；输出独立，满足 [VEKTO-C-018]。

| 原版 | x=0 | x=1 | x=2 |
|---|---|---|---|
| A NEON | 4b800000 | 3f800000（1.0） | 00000000 |
| Bopt RVV | 4b800000 | 00000000（+0） | 00000000 |

RVV VLEN128/256/512 × 默认/全一尾部六配置全部复现，FPCR=0 / frm=RNE 检查通过。
FMA 次序差异导致先抵消再加 1 与先加 1 舍入再抵消的不同结果；“数值相等或双方 NaN”也不接受此有限值差异。
原版 NaN clamp 反例同时保留在该运行输出，属于 C-017 域外的另一项原版不等价证据。

冻结源哈希与旧记录相同：
- A：`92203697f6f349fe1519cb50907639a2977d73caa56672f68bd2696e3d7d363d`
- Bopt：`7e0969eada80d7c9f5c75d2a0b0e43cf927a9d779e34c3996af6b6b0717f21f4`

复核 XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb` 的
`src/operators/convolution-nchw.c:649–671`：明确拒绝 NaN 上下界及倒置边界；
`src/microparams-init.c:590–598` 原样存储 scalar min/max。本用例满足这些检查。
调用可达性依据沿用下方历史报告和 REQUEST-REPAIR.md 所列的选择、打包、setup 与 wrapper 位置。
不新增条件排除此例，不引入容差，也不将求和顺序差异判成需要修复的 bug。

## 已撤回工件与交付边界

旧 `pkg/` 整体原样移到 `history/withdrawn-bfix-c017-20261112/`，另加撤回说明；
已作废的补丁及其生成/证明工件只作历史保存，不保留为活动交付包。
旧 runs、dev、work/impl 均保留。当前没有可验收的活动 pkg，也没有三 VLEN 整核等价定理。
旧库 v1.6 下的历史模型证明不冒充 v1.6.2 新验证；未来如继续构建包，必须钉库 v1.6.2、规则工具 v1.19。
没有完整门禁 rc=0，因此未执行“rc=0 后复制 pkg 到另一路径复检”步骤。

## 需要监督者

请登记 c06 为“原版不等价；C-017 仍不等价（有限值 FMA 顺序反例）”。
按最新交接的显式停止条件，本轮不继续旧 Bfix，不提出顺序修复，不再开展等价证明。
本轮复用了现有原版 harness 和调用路径分析，仅重跑反例并更新状态；无新定理，无失败重试，无超过两小时命令。

---

# 以下为撤回前历史进展（不得作为当前授权或交付结论）

# MSG-03c 最新续跑增量（2026-11-12）

仍未整核闭合，不能报告完整门禁 rc=0；没有等待语义修复授权的问题。

- 新的完整 Bfix VLEN128 生成/字段重放 `runs/rvv-proof-128-rowguard-01/status.json` 为 **250/270**，STANDARD 审计通过；包括初始化、返回及下一行读取义务。注释中保留路径上已有的 `h3<H`，未改变 C tokens 或输入合同。随后 `runs/rvv-next-rows-02`、`03`、`04`、`05` 分别补过 16/17 组的五个字段；这五项尚未并入一次新的完整三 VLEN 重放。
- `runs/neon-prefix-proof-all-01/status.json`：完整批准 lowering 的 A 初始化区间，61/61 字段在同一批次编译通过。`closure-status.json` 的最终 VC_Correct 与 61 份 STANDARD 白名单检查已通过；它只证明初始化前缀，不是完整 A。
- `runs/neon-intrinsic-dt-01/status.json`：实际执行 v1.6 发布的 NEON harness，在 O0/O2 下分别核对所用 18 个 intrinsic 的 **42,571** 个输入；使用原 provider 生成的检查函数及发布模型，无私有 intrinsic 合同。
- `runs/rvv-intrinsic-dt-04/status.json`：Bfix 所用 12 项（含 vsetvl）在 VLEN128/256/512 下分别 **7,883 / 7,947 / 7,250** 例，每种执行 O0/O2 × QEMU7.2/QEMU11.1.3/全一尾部策略，定义内 lane 与发布 Coq 模型吻合。非活动 lane 不跨优化级要求相等；每个优化级的两版 QEMU 完整输出相同。所有模型定理通过 STANDARD 假设审计。
- 两侧 intrinsic 差分已接入包主门禁；`runs/pkg-progress-03/status.json` 已从空目录完整重跑现有 **414 项检查，全部 PASS**，包/外部/ledger 结束复核稳定，整体 rc=3，五类整核欠账保留。该快照之后继续集成新的窗口/lane 引理，不把新增工件冒充已在该快照重放。
- `dev/OutputWindows.v` / `runs/output-windows-dev-09`：通用任意 NoDup 输出地址表的连续窗口借用、写回，以及窗口外 option 值保留引理已编译通过，尚待纳入整核 store 义务。`dev/RvvLaneFacts.v` / `runs/rvv-lanes-dev-01`：统一 RVV 行向量活动 lane 与完整输入 image 对应已编译通过。

本轮检查器修正：RVV 跨优化级比较仅覆盖合同定义的 lane；为原 provider 的生成检查文件补 Print Assumptions（原文件没有输出审计命令）。保持所有原始失败日志，未改变 intrinsic 模型。NEON 资源匹配用分离合取结合律规范化；未使用禁用的字段地址逆公理。所有批次配置 32 workers，每 coqc 有有限外层时限及 32 GiB 上限。

下一步：把输出窗口及 lane 引理接到 Bfix 实际 store，完成剩余循环进度；补完整 A C 循环、caller、合同变异/全链审计和完整非空见证。以下较早状态保留其原始历史记录。

---

# MSG-03c 续跑实时状态（2026-11-12 UTC）

**语义修复授权已执行；工作尚未完成，不能报告完整门禁 rc=0。**

- Bfix 最小补丁、fuzz=0 重建和 lowering 已实现，原版有限值/NaN 反例保留。最新补丁回归 `runs/pkg-repair-01/variant` 通过 1,134 组 × 13 配置。
- 新功能模型对应已完成：从 c03 冻结复用八个通用浮点证明模块，逐个在 v1.6 重编；`pixel_bits_correspondence`、`pixel_correspondence` 覆盖任意 binary32 输入，包括 NaN、无穷、次正规数、±0；不排除数据 NaN。边界值采用 XNNPACK 支持的非 NaN 条件。
- `runs/model-pixel-01/status.json` 是 fresh 源重编：136 个声明的 STANDARD 假设审计通过，含具体 H=N=1 几何见证及零数据像素见证。具体见证目前证明纯几何，不能冒充完整 C 空间前提的非空证明。另已补全输出 map 的通用写入/未写帧引理，正在纳入新门禁。
- `runs/neon-helper-proof-05/status.json`：从 XNNPACK 原文件提取四个实际普通函数体（doz/is_po2/round_down_po2/round_up_po2），完整 18 字段 VC_Correct 与 STANDARD 审计通过；263 组 C/QEMU 算术差分通过。helper 特化 q=16 来自 A 的实际调用；显式 n>=0 为 size_t 的固有范围，未缩小 kernel 域。
- `runs/neon-lowered-native-01/status.json`：完整工具生成 A 函数签名/函数体逐字节封装到原生头环境，原版 O2 与 lowered O0/O2 的 1,134 组差分通过，启用生成头的 alias check；不是手改 kernel C。
- `runs/neon-copy-01/status.json`：实际 include 工具生成的 copy 宏，O0/O2 各 100,011 组按位测试通过。
- Bfix 标量前缀仍为 27 字段完整 VC_Correct（仅局部前缀）。
- 冻结源复检 `runs/rvv-matrix-bits-01/vlen128/status.json`：完整 Bfix VLEN128 270 字段中 **238** 已编译并通过 STANDARD 审计，32 pending（仅 entail/return）。所有 partial_solve 与 safety 均通过；有限外层限时提升为 300 秒，原 10 个超时项全部通过。VLEN256/512 同源重放也已完成，三种配置均为 238/270，见 matrix 的最终 status.json。后续 initial/return 及第二行借还字段已分别编译通过，尚不冒充更新后的整批重放。
- 循环浮点局部值已从数值 `==` 改为 bits32 等式，保留 NaN/±0；早期数值等式 goal 明确作废。向量 undef 视图保留原定义，通过白名单内 eval_addr/csimpl 处理字段地址，绝不使用 addr_of_arrow_field_inv。
- 当前正确 bits 注释下，VLEN256/512 均已完整符号执行成功：`runs/full-rvv-256-bits-01`、`runs/full-rvv-512-bits-01`。这不是整核证明。
- B1 官方 points-to 扫描：300 定义、4,714 LHS 原子、无重复。包内扩展数组扫描：333 LHS 分支、8,370 存储原子、无文本重复；不声称能判定任意符号别名或自定义谓词。
- 共享批准工具已更新到 v1.19。`runs/tool-v119-01/upgrade.json` 保留 13 个重生成工件的新旧哈希；C/header tokens 完全一致，旧副本保存在该 run。ledger 已更新，`runs/pkg-progress-02/status.json` 从空目录重跑 152 项门禁全部 PASS，源/外部工具/ledger 结束复核保持稳定，整体 rc=3，明确保留六项整核欠账。

尚欠：完整 A C 循环、Bfix 的剩余内存/进度/长度义务及三 VLEN 整体闭合；完整 caller；完整空间非空见证；合同逐字相等与变异检查；统一 intrinsic 差分 gate 重放；最终全链审计。

复用说明：本轮冻结复用 c03 的八个通用浮点模块（约 1,000 行）、旧 c06/c05 的通用共享内存与窗口引理，并复用 W13 的 fsep_apply 思路和现有门禁结构。粗估省去了大部分浮点解码/FMA 对应和基础 SL 视图重建工作（约占纯模型/基础设施工作的六成）；不同 C 循环及完整准入的节省比例未做对照测量，不能据此计算整核完成率。

NEON 初始化前缀开发：`dev/prepare_neon_prefix.py` 在批准 lowering 的完整函数上只加入注释，并截取原始初始化区间供诊断，tokens 校验保持不变。`runs/neon-prefix-dev-05` 符号执行完成、61 字段；`runs/neon-prefix-proof-01` 中 45 字段编译通过且无超白名单假设。此工作尚在 dev，未计入整核证明。assert 条件补强均由已有 H/N/width/padding 前提推出；mask_table 在退出前恢复 int 视图，保留所有活跃局部状态，未改 C 函数体。

目前没有等待授权的问题。继续推进。所有开发运行均使用有限外层 coqc 时间/32 GiB 上限，批次配置 32 workers；历史结果不覆盖。

以下为 MSG-03b 时的历史报告，新状态以上文及新运行 status.json 为准。

---

# c06：f32-dwconv2d-chw（v1.6 续跑）

结论：**原版不等价的反例已复现；修复变体和整核证明未完成。**
已完整读取 MSG-03b-v16 及最新 E1-COMMON，解除先前 v1.5 缺库阻塞后继续执行。
当前需要监督者指定可批准的语义修复生成方式，详见 `REQUEST-REPAIR.md`、`REQUEST-TOOL.md`。

## 主要证据

最小有限值反例：H=1、W=3、input_width=12 字节、padding_top=1；
输入 `[1,-16777216,0]`，zero 行及其余可读存储全零；
权重 `[16777216,0,0,0,1,1,0,0,0,0]`；clamp `[-1073741824,1073741824]`。

| 原实现 | 输出 x=0 | 输出 x=1 | 输出 x=2 |
|---|---|---|---|
| A NEON | 4b800000 | **3f800000（1.0）** | 00000000 |
| Bopt RVV，全部三 VLEN | 4b800000 | **00000000（0.0）** | 00000000 |

A 累加次序为权重下标 `2,5,8,1,4,7,3,6,9`，Bopt 为 `1,3,2,4,6,5,7,9,8`。
目标像素中，A 先抵消 2^24 与 -2^24，再加 1；Bopt 先加 1 并舍入回 2^24，再抵消，得到 0。
默认“数值相等或双方 NaN”观察关系也不能接受此差异。

原程序运行：`python3 cex/run.py runs/finite-order-04`，rc=3；状态在该运行目录的 status.json。
RVV VLEN128/256/512、默认及全 1 尾部六组全部复现；启动检查 FPCR=0 或 frm=RNE。
零值正见证两侧输出 +0；单 qNaN 输入中 A 输出 NaN，Bopt 输出下界 ce800000，归为已有 NaN clamp 家族。

`python3 proof/check_model.py runs/model-finite-04`，rc=3：从源重编 v1.6 的 NeonLib、RvvModel，
四个 schedule 定理编译通过，含默认观察关系下不相等。Print Assumptions 仅含 STANDARD 中
四项经典/函数外延公理；无新公理、无 addr_of_arrow_field_inv、无战术级 timeout。
这是调用次序的模型证明，**没有证明整个 C 函数体到该模型的对应**。

## L1/L2、条件和变体

XNNPACK 固定提交 `867d5a344790802ee067be62f572c2e2722bf6fb` 的调用路径允许本例：
`src/operators/convolution-nchw.c:518` 选 3x3p1/stride1 CHW 路径；`:1308` 接受正尺寸 H=1/W=3；
`src/reference/packing.cc:4826` 原样打包权重和偏置；`src/operator-run.c:972` 原样传输入指针；
`src/microparams-init.c:590` 存放合法 clamp 边界。完整说明见 REQUEST-REPAIR，代码已钉入 ledger。

没有采用排除此反例的新条件，没有改用容差或限制输入值。
此处确立 E1 严格可替换关系不成立；不据此声称 XNNPACK 自身的容差数值策略有 bug。
零行、正尺寸、合法 clamp 均有调用代码依据，计划标 `[VEKTO-C-候选]`；
输入输出分离沿用 `[VEKTO-C-018]`。当前尚无最终 spec.c，不冒称这些合同已整核验证。

推荐 `[VEKTO-V-候选]` Bfix 同时恢复 A 的九 FMA 次序和 NaN 传播 clamp，保留两行展开/m4/分块作为优化目标。
这可能延长寄存器活跃期并影响预取/性能，需实测。原 C 未修改，未产生 Bfix 或人工兼容补丁。

## 包、复用和门禁边界

`pkg/` 是 PARTIAL 证据包，含原件、批准工具生成文件、v1.6 引用/pins、QEMU harness、Coq schedule 定理和入口。
v1.6 的清单哈希为 `c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f`，
与通知一致；所用库文件逐项通过清单核对。A 的全部 18 个 intrinsic、Bopt 的全部 10 个调用名及生成 copy provider 均覆盖。
名称覆盖不等于完成签名、合同或调用闭包审计。

批准工具 v1.18：RVV 60 条改写、0 拒绝；NEON 342 条改写、0 拒绝。
NEON 采用统一类型的无合同解析 shim、gcc 预处理和 X-C；未自定义 intrinsic 合同。
原始 A/Bopt/旧 harness 的哈希保持不变。

本轮部分门禁：

```
python3 pkg/proof/check.py --jobs 32 --run-dir runs/pkg-v16-02
```

该入口仅能返回部分结果 3 或失败 1，不会把未完成工作报告为 rc=0。
本轮实际结果：**rc=3，全部 63 个已实现检查通过，7 类必要门禁仍 pending**；
状态在 `runs/pkg-v16-02/status.json`，重跑另选空目录。
已实现：源码/工具/库 pin、库清单匹配、两侧 lowering 字节复现、原 C/QEMU 反例、
RVV lowering 后程序及真实 copy 体执行、统一模型从源编译和 schedule 假设审计。
status.json 的 pending 明列：语义修复、两侧 C 整核证明、spec/comparator/witness、
合同逐字相等加变异、B1/完整闭包/最终定理假设检查、库 intrinsic 差分在本包重跑、NEON lowering/copy 执行。
不把部分门禁称为完整验收，不把 schedule 引理计作整核闭合。

参考旧包 spec/地址框架、FmaModel、TerminalModel、复用图及 w22 门禁结构；
实际语义证明直接引用统一 v1.6 模型，没有复制旧 intrinsic 合同或沿用旧修复结果。
新增反例 harness、四个小定理和部分门禁。复用避免重写 FMA/NaN 模型；
未做受控比较，不能给可信节省比例。时间与 token 由监督者事件流统计。

## 需要监督者

共同要求禁止手改 C；当前批准工具只做保持语义的兼容 lowering，没有改变 FMA 次序/NaN clamp 的修复操作。
请指定独立、确定性、可审核的语义修复生成方式，不能把它归作保持语义规则或 QCP-006 补丁。
详见 REQUEST-REPAIR 的具体方案；旧 intrinsic 请求已全部解决。
在此之前不能完成 Bfix 整核证明及 rc=0，不能用新条件或公理绕过。

无超过两小时的单次命令。所有 coqc 外层 timeout=900s、单进程地址空间 32GiB，配置 32 workers。
未启动 QCP 整核检查，不声称遇到 QCP-006。

## 失败与重试记录

1. 上轮预检和报告保留于 `history/v15/`；v1.6 重新核查所有缺项。
2. `finite-order-01` 的 RVV 参数误用 -march；`-02` 的 minimal CPU 缺 atomic 扩展。
   读 validate.py 后改用 `generic_rv64+m+a+f+d+c+v+zvfh`，`-03` 成功，`-04` 增加环境检查与正/NaN 用例成功。原日志保留。
3. NEON 解析 shim 初稿把 void store 当有向量返回；修正声明生成逻辑后成功，未改 kernel。
4. 模型 `-01/-02` 定理已编译，但报告解析器误要求 closed、或未剥白名单行内注释，随后修正。
   `-03` 新观察定理缺 FloatLib import；按报错补 import，`-04` 四定理与假设审计通过。无同一 VC 连续盲试三次。
5. `pkg-v16-01` 的 NEON 字节比较失败：baseline 从 work/impl 生成，新包从 pkg/impl 生成，六处 assert 的 __FILE__ 不同。
   保留差异，改用批准工具对包内原件产生 baseline 后，从空目录跑 `pkg-v16-02`；未放宽比较或修改生成 C。
