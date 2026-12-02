# E1 c33 qs8-f32-vcvt 交付报告

## 结论与对象

主结果：冻结原版 A 与最终优化 Bopt 在未约束的 int32 zero_point 域不等价。现场 QEMU 在 VLEN128/256/512 都复现 `batch=1, input[0]=0, zero_point=128, scale=1`：A 输出 -128（`c3000000`），Bopt 输出 +128（`43000000`）。Bopt 将 zero_point 转为 int8，故 128 变为 -128；A 保留该例的 128。这个原域差异保留为主结果，不用条件结论替代。

在 C-007、C-018 和下列显式合同前提下，三种 VLEN 的原版整核条件等价已通过完整门禁与搬移复现。完整门禁结果见下表。没有修改 A/Bopt，没有修复变体，没有私有 intrinsic 合同，没有新增公理，没有 git 提交。

| 角色 | 冻结提交 | 文件 SHA256 |
| --- | --- | --- |
| A 原始 NEON | SALTy-rn `be16280c7812a7459c26c3ce82a47339a3d07718` | `d8dbc84351f0154858b2bd940ea42a1e3031ec75a03640a4842a164e219a4063` |
| Bopt 最终 RVV | optimized-rvv-kernels `80feb4564cb470de301062109b6f89db672bdf9d` | `fd491770f91529fa666cd8b844a8186f25725b85d77401862a5f37cecc98fb02` |

原版及抽取 harness 均在 `pkg/impl/`。统一库固定为包内 `intrinsics-v1.7.4`，ledger 同时钉住 `MANIFEST-v174.json`、`SHA256SUMS-v174` 及官方 manifest 内的源文件；规则工具完整 vendor，固定 v1.23.10。所有 lowering 都调用包内工具，由生成器断言 QCP 注解函数体与工具 lowering 产物在移除注释后 token 对应，没有人工兼容改写。

## 条件、观察关系与证明范围

- **[VEKTO-C-007]** `-128 ≤ zero_point ≤ 127`。这是既有登记条件；本轮重新核实固定 XNNPACK `867d5a344` 的调用路径。`src/tensor.c:64–70` 对 qint8 检查 `(int32_t)(int8_t)zero_point == zero_point`，`xnn_validate_quantized_tensor` 在 332 行调用检查；`src/subgraph/unary.c:290` 传递输入张量零点，`src/operators/unary-elementwise-nc.c:275` 将输入量化参数交给 init；`src/microparams-init.c:1226–1234` 的 qs8→f32 init 复制它，配置文件 `src/configs/unary-elementwise-config.c:2847–2858` 绑定转换 kernel 与该 init。冻结快照与文件校验和在 `pkg/evidence/xnnpack-867d5a344/`。这里的 init 接收量化参数结构，不能误称其参数类型本身为 int8。该依据限定于经过检查的张量调用链，不声称任意直接 ukernel 调用都自动满足 C-007。
- **[VEKTO-C-018]** 输入与输出不重叠；组合规格中两份输出也相互分离。分离逻辑合同还要求参数 zero_point/scale 字段所有权与数组资源相容。
- `batch > 0`，正确定义的数组对象/指针和容量；合同显式保留 `batch ≤ 4611686018427387903`，对应 float 输出对象字节容量的 64 位上界。输入持有 `batch+7` 个可读字节（尾部余量），其字节内容任意；输出各有 `batch` 个 float 容量；参数指针与相关字段可用。可读范围只做静态分析，没有访问范围实验。
- scale 是任意 binary32，包括零、无穷和 NaN；未增加 C-017 或正/有限 scale 限制。输出观察为逐元素数值相等或双方均为 NaN，合并正负零，忽略 NaN payload 与浮点异常标志。这不是位级等价，也不自动保证任意消费者可替换；程序组合需消费者尊重该关系。
- RVV 固定 VLEN128/256/512，RV64 V1.0、vstart=0、frm=RNE；NEON 使用 FPCR=0，编译前提包含 `-ffp-contract=off`。输入长度不固定，但不宣称任意硬件 VLEN。

已证明的目标是相对于钉住的 intrinsic 合同、QCP C 语义/地址内存模型和标准白名单假设的 **C 层部分正确性**。不宣称终止性、编译器或机器码/完整 ISA 的端到端正确性。模型可信性有原生差分证据辅助，测试不能替代 ISA 语义证明。Coq 的非空数据见证与实际分离 C 对象调用都纳入门禁；不把纯数据见证夸称为任意抽象地址模型中完整堆断言的可满足性证明。

## 整核证明与门禁

NEON 323 项、每个 RVV profile 42 项、每个共同规格/比较器单元 19 项，共 506 个必需字段；每项编译后装配对应 `VC_Correct`。三种 RVV profile 保留原双块结构，第二块可为零长，使用库 `where(avl0)` 合同，没有排除小 batch 或删掉第二块。NEON 保留 8 元素循环和 4/2/1 尾部分支。

完整门禁包含：源码/工具/库身份（运行开始和结束各检查一次）；从空目录重建模型与 lowering、QCP 目标、逐字段证明及模块装配；完全限定名、仅 Require 上下文的 `Print Assumptions` 白名单审计（含策略与本地数学引理）；7 个目标 B1 扫描；共享及 caller/callee 合同逐字比较与实际变异拒绝；调用闭包；原版反例及条件域差分；原版/lowering 差分；本题相关 intrinsic 与新生成 Coq 数据差分；实际生成 copy 体、比较器体及 C/Coq 见证。禁用 `addr_of_arrow_field_inv`，没有 Coq 战术级 timeout。

原版差分每个 VLEN 在 C-007 下检查 372463 个元素，无上述观察关系差异；原域反例分别保留。相关 intrinsic 差分覆盖 14 项 NEON（22805 个用例各跑 O0/O2）、6 项 RVV 的三种 profile、AVL=0 和两侧实际生成的 copy；新生成 32 个 Coq 数据检查。RVV 还使用两个 QEMU 版本及尾部全一策略对照。比较器执行实际函数体，393 个用例，并用新生成 Coq 检查对应结果。有限差分集只作接口/模型证据，不充当全输入证明。

开发运行用 jobs8；最终门禁 jobs32。每个 QCP 限 64 GiB、coqc 限 32 GiB，均有有限外层 timeout。资源记录用 Python resource，不依赖 `/usr/bin/time`。完整命令、逐命令 rc、墙钟、限制与日志在运行目录。`--stage` 开发路径总返回非零，只有完整门禁允许 rc=0；部分状态不标记整核已证。

| 新鲜运行 | rc / 整核通过 | 墙钟秒 | 子进程 user / system 秒 | 最大单子进程 RSS GiB |
| --- | --- | --- | --- | --- |
| `final-174b` | 0 / true | 867.949 | 5441.579 / 440.297 | 1.959 |
| `final-relocated-174b` | 0 / true | 801.904 | 4869.527 / 395.009 | 1.961 |

两次均为从空目录开始的完整 `--jobs 32` 门禁，不包含开发阶段的部分结果。起止 UTC、完整命令与资源明细另见 `evidence/replay-summary.json`。命令（在 work 下）：

```sh
timeout 7000 python3 pkg/proof/check.py --jobs 32 --run-dir final-174b
timeout 7000 python3 pkg-relocated-174b-final/proof/check.py --jobs 32 --run-dir final-relocated-174b
```

上述目录已含本次产物，重新执行须换用新的空目录。`pkg-relocated-174b-final/` 是只复制 pkg 得到的新路径，重建未依赖 work/impl 或开发脚本。两份 `status.json` 均记录 `passed=true, partial=false, whole_kernel_verified=true, rc=0`；共享 ledger SHA256 为 `4799e9dc3a1b297088d96311d0831fd33610e0ef816a1acc8c00d1e26da8b2b9`。关键状态与审计还分别归档在 `pkg/evidence/final-174b/`、`pkg/evidence/final-relocated-174b/`。


## 复用与新增

本题用到的 intrinsic 合同与数值模型均复用统一库；参考旧 qs8-f32-vcvt 包的规格/模型/列表方法、W16 的 NEON lane 与浮点桥接、c14/c16 的门禁/扫描/地址事实/抽象化证明方法和差分生成框架。没有沿用旧 RVV/B0 的证明结论，也没有使用旧私有 intrinsic 合同或历史 `.vo` 作为本轮成功依据。

新增或适配了原版 NEON 的 8 元素/尾部分区证明、优化 RVV 双块循环与零长第二块证明、signed 转换对应、任意 scale 的 NaN 乘法观察桥接、输出前缀拼接、实际比较器共同规格、可靠策略、见证，以及可搬移的整包 runner。复用预计节省对应模型/NEON 桥接开发的一半左右；这是描述性估计，没有无复用对照实验，不能作为实测效率提升。

## 重试、成本与需要监督者事项

最初 v1.7.3 缺 signed int16→f32 加宽合同且 AVL=0 不可用，曾按规则停止；v1.7.4 已解除，原请求和初轮报告存档在 `evidence/`。开发证明初次失败包括数组地址/尺寸化简、NEON 尾部资源拼接、RVV 输出前缀与共同规格装配；通过地址事实、列表引理、显式尾部分区和按义务选择证明脚本解决，未改 kernel 或减少合同输入域。

初次相关 intrinsic 差分因旧生成器未列 f32m8 copy 失败，随后改为调用钉住规则工具生成实际 copy 头，并对所有 lane 初始化后执行独立测试；初次 helper 审计错误要求 `Closed under the global context`，改成与其他单元一致的完全限定名标准白名单审计。两次早期完整脚本曾返回 0，但归档时再次核对源码身份，发现 ledger 误收了会变化的 `.lia.cache`。因此这两次不作为最终交付复现证据；保留 `final-174`、`final-relocated-174` 原记录。修正为排除求解器缓存、所有验证器以 run 目录为 cwd，并新增门禁结束后的源码哈希复检；重新冻结后重跑原路径与搬移路径的完整门禁，最终结果仅取上表的新一对运行。该问题没有改变任何数学证明、kernel 或规格。旧两次墙钟分别为 924.883 秒和 838.987 秒，均计入重试成本，不计作新一对最终复现。初次规格生成缺 `XNN_OOB_READS` 定义，补齐预处理声明后重新生成；均保留失败记录。开发证据位于 `dev-*`，索引为 `evidence/attempt-inventory.json`；任何部分运行都不算整包通过。

MSG-RESUME 另记录上一轮因额度暂停；本轮按该消息续作，实际 quota 读数未从工具观察，不作百分比推断。精确累计 token/API 金额、模型/排队/人工等待分摊不可从当前工具取得，均记未知。开发恢复运行中部分状态的累计墙钟口径不完整（含混合/恢复状态），不把它们求和伪装总工期；保留逐命令记录与失败日志供审计。最终两次新鲜运行的独立墙钟及子进程资源见上表，子进程 maxrss 是最大单个子进程 RSS，不是所有并发进程之和。未测性能，也未做源码修复，不能从 QEMU 正确性运行推断优化收益。

无需补库、工具规则或源码修复；交监督者按现有 C-007/C-018 与既定观察关系审阅结论及证据。工作仅写当前 work，未提交 git，未改动其他任务文件。首轮旧报告保存在 `evidence/REPORT-before-lib174.md`。

交付报告定稿 UTC：2026-11-30T00:29:10.436186+00:00。最终完整运行已结束。
