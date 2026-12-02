<!-- CONTINUE-CURRENT-STATUS -->
# MSG-continue 当前状态

**已完成：原版 A ≠ Bopt。** 从空目录运行 `python3 pkg/proof/check.py --jobs 32 --run-dir runs/final-original-inequivalence-04`，最终 **rc=0**、`passed=true`、`partial=false`、`whole_kernel_verified=true`，全部14项门禁通过。内核571/571、调用者18/18；覆盖RVV VLEN128/256/512。详见 [最终状态](runs/final-original-inequivalence-04/status.json)。

该结论在 C-018（输入与输出不重叠）、固定硬件配置、统一库 FP 环境以及显式 QCP 前端表示边界内成立；公开等价 Ensure 已被反驳，没有标记其成立。

下文保留阶段性历史记录（其中 466/571、rc=3、pending 清单等均指旧冻结候选），最新证据以文末续作记录及最终 fresh status 为准。

---

> 最新裁定：MSG-02e 已明确采用 C-018，不覆盖原地调用。下文较早的别名询问和停工理由已失效；本轮继续进行 C 合同证明。

# E1 f32-dwconv-minmax

## 第一阶段

计划已完成，见 [PLAN.md](PLAN.md)。MSG-02a 已批准进入第二阶段 a；该消息明确允许暂不等待补库完成原件反例、可达性分析与 harness。未进行第二阶段 b，没有 QCP/Coq 运行，也未修改 A/Bopt 或实施修复。

## 第二阶段 a

**结论：冻结 A 与 Bopt 在合法 microkernel 输入上不等价。** 已用 Zig 0.15.2 编译未修改函数体，在 QEMU 7.2、11.1.3 上复现。A 使用 AArch64；Bopt 使用 RISC-V，VLEN128/256/512。有限数累加反例不依赖 NaN 或布局差异。

### 输入与实际输出

反例编号对应 [cex/harness.c](cex/harness.c) 的 mode/id 1–5。均 width=1，offset/pixelstep/output_increment=0，表步长=3 个指针，所有行和权重均真实分配、初始化、有效且不与输出重叠。除特别列出外全为 +0；bounds 为 [-2^25,+2^25]，比特 cc000000/4c000000。channels=4 时各 lane 同值；channels=1 仍分配足够 packed4 输入/权重 padding，不依靠越界。

| id | 输入 | A 输出比特 | B128 | B256 | B512 |
|---|---|---|---|---|---|
| 1 布局 | channels=1；i0=1 (3f800000)，w[4]=2 (40000000)，其余权重0 | 40000000 | 00000000 | 00000000 | 00000000 |
| 2 有限累加 | channels=4；bias=2^24 (4b800000)；i0=k0=0；i1=-2^24 (cb800000)、k1=1；i2=k2=1 | 00000000 ×4 | 3f800000 ×4 | 3f800000 ×4 | 3f800000 ×4 |
| 3 NaN bias | channels=4；bias=7fc00000，所有输入/tap权重0 | 7fc00000 ×4 | cc000000 ×4 | cc000000 ×4 | cc000000 ×4 |
| 4 NaN lower | channels=4；lower=7fc00000，其余数据0、upper=2^25 | 7fc00000 ×4 | 00000000 ×4 | 00000000 ×4 | 00000000 ×4 |
| 5 NaN upper | channels=4；upper=7fc00000，其余数据0、lower=-2^25 | 7fc00000 ×4 | 00000000 ×4 | 00000000 ×4 | 00000000 ×4 |

此表在 QEMU 7.2 与 11.1.3 上完全相同。id2 的 A 顺序为 FMA0、独立 MUL1、FMA2、ADD；2^24+1 的 ties-to-even 舍入使结果变成0。Bopt 先与 -2^24 相消，再加1，结果1。明确 vfmaq 而非 vmla；编译使用 `-O2 -static -ffp-contract=off -fno-fast-math`，没有把融合 intrinsic 拆成普通乘加。

### L1 调用可达性与边界

依据固定 XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`，以下路径相对 `benchmark/XNNPACK/`。本轮读取源码并核对行号，没有启动完整 operator 集成测试。

- **A 的来源对应：** `src/f32-dwconv/gen/f32-dwconv-3p4c-minmax-neonfma-acc2.c:21`；比较函数左花括号以后的完整文本，与冻结 A 完全相同。`src/f32-dwconv/f32-dwconv-minmax.inc:19` 注册该 microkernel，channel tile=4、primary tile=3、scalar minmax init。`test/dwconv-microkernel-tester.h:41` 只要求 channels≥1，`:73` 按 channel tile 向上取整 padding；不存在“channels必须是4的倍数”依据。
- **布局差异可达于此 microkernel 契约：** `src/reference/packing.cc:4246` 的 ghw packer，`:4258` 开始固定 channel tile 分块，复制 bias 后推进 channel_tile，各 tap 后补齐 channel_tile−cr_block_size；`test/dwconv-microkernel-tester.cc:674` 用实际 packer、指定 channel_tile 构造权重。因此 channels=1 的固定 packed4 是正常尾部布局，不能新增 channels%4=0 排除它。候选 padding 取0，与该 tester 的预清零相容（`:673`）。Bopt 自带 harness 使用另一种动态打包，不是同一共享字节 buffer。**保留原版布局差异，[VEKTO-V-候选]：按 packed4 寻址并限制每次处理块不越过4通道边界，仍正确处理尾部。** 这是方案，未实施；若改为逻辑权重经两种 pack 比较，须明确另一个规格，不能替换当前主结果。
- **有限数累加差异可达于数值输入域：** `src/operators/convolution-nhwc.c:2297` 的 f32 创建入口直接接受 kernel/bias 指针，`:2322` 附近把它们传给 context；`:1371–1373` 选 f32 packer，`:309–315` 实际调用，packer逐项复制权重、bias（`src/reference/packing.cc:63`）。`src/operators/convolution-nhwc.c:3698` 的 setup 接受 float input，传至公共 setup；没有要求数值满足精确加法结合律。该反例所有数有限且 bounds 合法，不能用无NaN条件消除。**保留为主要非等价结果，[VEKTO-V-候选]：恢复 A 的 FMA0/MUL1/FMA2/ADD 运算顺序，保留软件流水与可保留的载入提升。**
- **NaN accumulator 与 NaN bounds 不同：** bias复制无数值过滤（packing.cc:63–68），仅排除 NaN bounds 不会排除 NaN bias 或输入产生的 NaN。本 kernel 的直接合同允许 id3；仍保留传播差异。按 P-NaN，id3/4/5 归为同一类，不计三项独立问题。**[VEKTO-V-候选]：clamp 前后用经库支持的比较/merge恢复 NaN 传播；先处理 accumulator，合法 kernel bounds 下仍须考虑 bound 传播。** payload 不作为新增专项工作。
- **NaN bounds 在 operator 路径不可达：** `src/operators/convolution-nhwc.c:922–949` 的 check_output_range_f32 在 NaN min/max 时返回 invalid_parameter；`:1671` 调用 variant->check_output_range，`:1390` 等 f32 variant 指向该检查。`:1232–1250` 使用 dwconv config 的 init，而 `src/microparams-init.c:590–598` 只复制 bounds。**[VEKTO-C-候选]：仅在成功创建的 f32 convolution operator 调用范围内，加入 min/max 非NaN且min≤max。** 该条件由调用验证支持，但对任意直接 microkernel 调用不成立；它只排除 id4/5，不能排除 id1/2/3。未据此修改 spec。

**默认 dispatch 限制：** `src/configs/dwconv-config.c:194–198` 当前 AArch64 默认3p选择的是 **3p8c neonfma**，不是本任务的3p4c acc2。故上述“可达”表示该已注册、具有真实 packing/test 调用约定的 microkernel 的合法数据域，以及 operator 参数验证不排除的数据；本轮**没有证明当前默认 operator 会调到 A，也不声称在未改 dispatch 的现成 operator 上复现 A↔Bopt bug**。Bopt 本来就是 E1 翻译产物，不是此 XNNPACK 默认注册项。这个范围限制不构成排除 E1 合法输入的条件。

### 差分 harness、封存与重放

- [cex/harness.c](cex/harness.c) 包含两个冻结原函数体，未引入 intrinsic shim/合同，普通 C helper 均实际执行。
- [cex/expected.json](cex/expected.json) 保存完整101用例参数及8个配置的 stdout 原始比特文本；[cex/run.py](cex/run.py) 正常路径逐字节比较该 JSON 序列化结果，不更新预期。
- [cex/pins.json](cex/pins.json) 钉住冻结源、harness、Zig 和两个版本 QEMU 的二进制哈希；运行前检查。status 另记录运行脚本/ELF 哈希、完整 argv、每条命令退出码与耗时、stdout/stderr位置。工具共享动态库没有额外复制封存，环境可信边界保留。
- [difftest/README.md](difftest/README.md) 说明第二阶段 b 的复用入口与输入协议。101用例由5反例、48几何正对照、48整数packed4差分组成，覆盖三种宽度、通道尾部和向量容量边界、zero sentinel、非零 offset/pixelstep、output gap。
- 48几何正对照在全部配置输出0且 gap 保持 guard。101用例中每个 RVV 配置均有47例与A不同；有限整数矩阵中的布局差异也如实封存。**不同 VLEN 的整份RVV矩阵不完全相同**，这是动态权重布局的可见影响；不能从反例表跨VLEN一致推断全部矩阵一致。两个 QEMU 版本同一 VLEN 的结果需逐字节相同。
- 第二阶段 a 不是证明门禁，成功 receipt 明确 `partial=true`、`passed=false`、`stage_2a_passed=true`、rc=3；未签发完整证明 rc=0。

运行记录：`runs/stage2a-02/` 为首次成功封存；`runs/stage2a-replay-03/` 为新空目录正常重放。可重放命令：

```sh
python3 cex/run.py --jobs 32 --run-dir <新的空目录>
```

预期退出3，表示此阶段成功、整核证明尚未完成。不得由监督脚本把所有非零码无条件归为原程序反例；应核对 stage_2a_passed 和日志。

### 复用、成本与重试

复用 W14 的原件双目标编译/QEMU、expected JSON 原始结果对照及有界QEMU重试结构；用新的 dwconv harness替换用例和调用。旧 FmaModel 和旧布局反例只作分析参考，未调用旧证明/旧合同。复用省去 runner 与反例组织设计，粗估节省准备时间30–50%，无受控计时，不能作为实测成本收益。

`stage2a-01`：A/RVV编译成功；QEMU7 VLEN256 一次宿主信号11，无stderr，其他配置成功。用相同 ELF/input 单独诊断重跑立即成功，保留 diagnostic-vlen256.stdout；不归为 kernel 或证明失败。随后参考 W14 加入一次有界、带独立日志的QEMU信号11重试，并加入QEMU11交叉检查与独立数值/gap断言。未修改任何kernel。`stage2a-02` 和 replay 的所有实际尝试由status逐项记录。

本阶段没有VC尝试/重试、没有性能测量、没有修复变体实现。墙钟与命令耗时见各status；精确会话token usage不可观测，仍记未知。

## 需要监督者

审阅可达性范围、[VEKTO-C-候选] 与三个语义修复方向；NaN类合并处理。统一库补项与规则版本以维护者通知为准，尚未重新核查补库状态。进入第二阶段 b 前重新冻结库、工具、模型桥接和环境前提，不继承旧证书。

按 MSG-02a “这一阶段不写证明，也不碰QCP。做完就停”，本轮在第二阶段 a 完成后停止。

## 第二阶段 b（MSG-02b）：部分完成，尚未达到整核验收

**原版 A≠Bopt 的 C/QEMU 主结果保留；尚未完成“两个已证 C 合同 ⇒ 形式化原件反例”的连接。** 当前 `pkg/` 是明确标记的 partial 包，不是合格整核证明。不能把下面已检查的数学定理替代 C 函数体证明。

### 最新裁定的落实

- 统一库改为只读引用 `intrinsics-v1.1/`，SHA256SUMS 的 SHA256 为 `a2b11fb7a5e322e1cc4ed96bf11a92b9ab4f46f5ebc30350521458f12e0bc71a`；245条清单逐项核验通过。已读新增项说明及裁定21–22，m4 FMA请求已解决。
- A/Bopt 保持原始哈希，第二阶段a的 `cex/expected.json` 在pkg内逐字节保留。检查器重跑原件，而非运行旧shim或替身。
- 规则工具采用包内钉住的 v1.15.0（本kernel不依赖R48）。RVV改写24项、0拒绝；NEON预处理后X-C改写50项。两侧输出可由工具重放，未手改函数体、未应用人工兼容补丁。
- **撤回早先实施求和顺序修复的方向：按MSG-02b不实施。** 先前REPORT中的 `[VEKTO-V-候选]` 仅为历史方案，非已批准待实施补丁。布局现在记作 **BOPT-候选**：动态vl打包与原A的packed4调用布局不一致，只保留修复方案，不实施。NaN仍算一类；不以C-017掩盖全有限数反例。

### 已实际由 Coq 检查的内容

`pkg/proof/coq/Schedules.v`：使用v1.1的 `nl_fma/nl_fmul/nl_fadd/nl_fmax/nl_fmin` 与 `rv_ffma/rv_fmax/rv_fmin`，定义两侧具名lane函数。`finite_witness_A_bits` 得0，`finite_witness_B_bits` 得1065353216，`finite_schedules_not_related` 否定数值相等或双方NaN的观察关系。

`pkg/proof/coq/Program.v`：参考旧DwProgram的地址几何与最后写入模型，分别定义 `A_result` 和 `B_result`，保留packed4/动态vl布局差别、像素/通道块遍历差别及zero sentinel offset规则。`whole_models_finite_counterexample` 对任意容量N≥4、任意满足统一库 `vsl_ok N vf` 的**全称参数vf**，证明反例首输出不满足观察关系；涵盖三种实际VLMAX=16/32/64。没有把vf声明成Parameter/Axiom。

这些定理及统一库数学依赖均从`.v`重编译。Print Assumptions仅出现STANDARD白名单中的4项：`Classical_Prop.classic`、两个ClassicalDedekindReals决策项、`FunctionalExtensionality.functional_extensionality_dep`。没有新增公理、Admitted或被禁止的addr_of_arrow_field_inv。

**限制：** Program.v是纯参考模型；当前不可变F/P的定义尚未建立对任意原C调用的refinement。NEON统一算术合同允许操作数交换导致的NaN两值结果，最终C合同也须经观察关系连接，不能简单声称payload逐比特等于确定性lane函数。

### 具体未闭合义务及诊断

原函数体到两个具名程序模型的完整合同、NEON和三种VLEN RVV的全部VC、跨单元合同逐字比较及变异、typed调用闭包和非空有效内存witness、spec.c公开观察函数的QCP证明均未完成。`pkg/spec/STATUS.md`和ledger的pending清单明确列出。当前没有生成完整kernel的VC证明，也没有把旧包的成功字段挪来充数。

NEON入口诊断：用实际工具输出及逐字引用的v1.1合同头解析。最小emp诊断停在qcp_assert前提；给出正channels/width和实际params字段所有权后，可经过两次vdup并进入外层do，随后在 `input[0]` 报“没有该地址的已拥有内存单元”。见 `pkg/proof/diagnostics/neon-entry.log`。这只说明诊断尚缺指针表/数据映射所有权，并不是程序反例或QCP崩溃；两个诊断合同均未用于签发证明。旧包的映射策略和全套循环证明不能原样接到统一数组合同，需要明确的借用/归还桥接及新的流水不变量。

### 历史范围问题：公开内存域（已由 MSG-02e / C-018 解决）

旧包spec.c:14、27的核心所有权为 `dw_data(F) * dw_ptr_data(P) * dw_output(W,O)`，把输入/权重只读区与输出分离。新模型也暂按不可变读取内存设计。但冻结A/Bopt仅params带restrict；input、weights、output的签名没有足以推出互不重叠的限定。**不能从const指针推出其指向内容不会被另一个指针写入。**

本轮补查固定XNNPACK的公共头、convolution-nhwc.c、dwconv声明、subgraph与runtime，尚未找到覆盖所有直接kernel调用的输入/权重与输出不重叠承诺。runtime.c:381附近说明部分算子的in-place分配优化；这不足以证明任意外部setup地址或直接调用不别名。默认AArch64 dispatch也不选择本kernel，不能用另一kernel的默认调用路径直接签发此域的合法性证据。

因此需要监督者确认：E1 c02是否明确沿用旧包的分离所有权域，并提供/确认其调用依据；若目标包括原C可定义的输入/输出别名调用，则应扩展程序模型，使写入影响后续读取（尤其Bopt预取和循环交换），不能只加强前提。**当前没有新增不重叠条件、没有据此排除输入，没有宣称它是已获准的VEKTO-C条件。** 这是通用功能合同的范围问题，不影响第二阶段a使用完全分离缓冲区的反例有效性，也不把已发现的不等价变成等价。

按共同要求“遇到需要裁定的问题（新条件…）…写进REPORT…就停下”，在此处交回范围裁定。此前库缺项已经解决，当前不再以缺intrinsic为阻塞理由。

### 检查命令、状态和重试

在pkg目录运行：

```sh
python3 proof/check.py --jobs 32 --run-dir ../runs/stage2b-check-02
```

该版本只有partial检查；正常完成也必须rc=3、partial=true、passed=false、whole_kernel_verified=false。完整源代码/工具/库哈希检查、原件C/QEMU逐字节重放、两侧规则工具重放及Coq数学模型检查均纳入；完整C证明相关门禁仍为false。**延长timeout或重复运行此命令不会自动补齐缺失证明，不能把它包装成“交监督者长跑即完成”的命令。** 所有coqc有1800秒timeout和32GiB地址空间上限，工作槽配置32，依赖关系限定实际同时运行的模块数。

记录：`runs/stage2b-math-01/` 保留初次Coq检查和调试日志；先修正-Q根目录覆盖子命名空间的构建配置，再补显式FloatLib/Bool导入，随后Schedules和Program普通编译成功。没有对同一个数学VC盲重试。`stage2b-check-01` 的所有原件重放/改写/Coq编译已成功，但assumptions解析器误把标题“Axioms:”也当成公理名，故rc=1；修正为过滤这个标题后，在新空目录 `stage2b-check-02` 重跑。未扩大白名单、未改变证明以绕过检查。

本轮新增：两份具名数学模型/反例证明、只读库与工具ledger、公开观察C草稿、partial检查器。复用：旧包的几何/覆盖顺序建模方法，W27的具名函数反例结构，W14/W22的原件重放和status设计。没有复用旧intrinsic合同。复用省去框架和反例定义准备，估算节省相关准备工作30–50%；整核合同桥接成本尚未测，不给出已节省整核工时的数字。精确token usage未知；命令耗时在status中保留。没有性能测试或源码修复。

最终实测：stage2b-check-02 已结束，rc=3，无执行错误；5项已实现检查通过，4项整核证明门禁未完成，partial=true、passed=false、whole_kernel_verified=false。状态见 [status.json](runs/stage2b-check-02/status.json)。

## MSG-02e / C-018 后的继续工作（本节覆盖上面的历史别名询问）

**C-018 已获批准并落实；不覆盖原地调用，不再请求别名裁定。** 四份实际验证单元的 Require 都使用 `dw_data(F) * dw_ptr_data(P) * dw_output(W,O)`。`pkg/spec.c` 标记 `[VEKTO-C-018]`，按配置包含与实际验证单元逐字一致的完整 kernel 声明合同。只读地址映射允许多个读取窗口共享地址；输出采用唯一单元所有权，未另加像素输出窗口互不重叠条件。

原版 A/Bopt 保持冻结哈希，未修改求和顺序、权重布局或 NaN 语义。C/QEMU 有限数反例仍为 A=0、Bopt=1，三种 VLEN 均成立。本轮没有把这个既有反例改称为已由完整 C 合同推出的定理。

### 本轮新增并实际检查的连接

- 从旧 dwconv 包复用只读单元/指针表的有限地址映射、借用/归还和输出单元所有权。从旧 vadd 包复用通用分离逻辑 frame 策略；从旧 dwconv 的支持模块复用安全的字段地址转换。仅复用内存与证明基础设施，不使用旧 intrinsic 合同，不使用被禁止的字段地址逆公理。
- 新增通用 `FloatArray` 连续窗口借用/归还和输出写回引理、15 条内存策略及其完整 `Strategy_Correct` 模块。它们只连接包的内存表示与统一库数组表示，不定义任何 intrinsic 语义。
- 新增具名模型的 C 侧内存接口、循环/流水不变量、动态 vl 的全称参数，以及与统一库真实加载合同匹配的 ghost 参数。四份实际 C 函数体完整符号执行已经完成，接口共 571 项义务：NEON 241，RVV 各 110。
- `SourceFacts.v` 检查进展初值/完成值、数值或双方 NaN 的自反性、padding/可读窗口等事实。`SourceAddresses.v` 检查 64 位截断、地址递推及 zero sentinel 分支的地址模型连接。浮点上下界用 Coq 精确值相等 `dw_same` 绑定，避免误用浮点 `==` 排除 NaN。
- `SourceWitness.v` 在具体的有限只读地址映射和输出状态上检查 A 首输出为 0、Bopt 为 1；`cex_source_models_unequal` 对任意容量 N≥4 及任意满足 `vsl_ok N vf` 的 vf 成立。它仍是模型层定理，完整 C 合同连接未完成。
- 新增 kernel 完整签名/With/Require/Ensure 的逐字比较及前后条件变异检查；四份验证单元去注释后的函数 token 均与规则工具输出一致。`ledger.json` 钉住新增脚本、证明源和工具。没有提交 git。

这部分复用省去有限地址映射、单元所有权和 frame 基础设施的重新设计，粗估节省相关基础设施准备工作 30–50%；没有受控计时，不把这个估计当作整核成本收益。新写的数组桥接、流水不变量和统一库算术观察桥接仍有明显成本，精确 token usage 不可观测。

### 义务与重试纪律

首轮完整诊断 `runs/c018-vc-all-01` 为 219/571 项通过。随后一份候选的完整诊断 `runs/c018-vc-all-04` 为 349/571 项通过；该轮部分任务遇到依赖模块重编译造成的短暂版本不一致，已保留原日志，不把那些环境失败归为 kernel 或公式反例。后续定向结果不与这两个数字拼接成完整证书；最终结果以空目录 fresh replay 为准。

`c018-vc-focused-03` 的 12 项有 11 项通过；剩余加载后借用转换改为直接策略后，在 `focused-05` 的 8 项全部通过。`focused-06` 的 22 项因候选开始时新 tactic 模块尚未编译而失败；完成模块编译后 `focused-07` 通过 19/22。定位实际公式后调整 frame 搜索次序，`pending-08` 对上轮失败集的 118 项通过 70 项。尾部内存定向检查 `tail-10` 的 4 项全部通过。

zero sentinel 的 `entail_wit_2_*` 已反复检查实际目标与假设；直接逐分支证明可验证部分地址连接，通用策略仍未闭合全部分支。依共同要求对重复失败的义务停止盲试，保留失败脚本、原始义务和诊断记录。没有以加强 Require、增加公理或更换 intrinsic 合同来处理这些失败。

具体有限映射的 `dw_valid`/有效堆非空性尚未纳入已接受证明；候选位于 `pkg/proof/diagnostics/SourceWitness-valid-candidate.v`，不进入数学依赖 DAG，不作为已证明见证。多次有界诊断超时均保留；这不影响已通过的具体模型输出反例，也不满足完整 typed witness 门禁。

### 当前尚未完成，需继续证明（无需重新裁定 C-018）

完整 C 函数体到两侧具名模型的合同尚未闭合。剩余类别包括 zero sentinel 分支的自动化连接、循环写回与进展组合、NEON 两值算术结果的 NaN 观察桥接、RVV 流水寄存器/尾部列表及分块进展。尚需组装四个 `VC_Correct`、完整 typed 调用闭包及有效堆非空见证，证明公开 `spec.c` 观察函数，再由已证 C 合同推出原版有限数不等价。

这不是新的 alias、intrinsic 缺项或用户条件裁定请求；是当前未完成的证明工作。包维持 partial，不能签发 rc=0。依共同要求保留重复失败的 VC 和实际公式供继续工作，不以局部通过充数。

### 全包检查

新版 `proof/check.py` 从空目录重跑原件 C/QEMU 和规则工具、内存策略生成、合同逐字比较与变异、函数 token 保守性、全部数学/内存证明的依赖构建、四份实际 C 单元的完整符号执行、全部 571 项 VC 编译和 STANDARD 公理审计。32 个工作槽；数学 coqc 为 1800 秒/32 GiB，单项 VC 为 120 秒/16 GiB，tactic 限时 30 秒。启动新批次前可用内存约 1049 GiB，VC 批次的 32×16 GiB 总预算为 512 GiB。

`runs/c018-check-fresh-01`：原件重放和规则改写通过；新增策略重放命令误写 `--arch64`，工具立即拒绝，rc=1。这是检查器参数错误，不是证明失败。查阅实际工具 `--help`，修正为 `--arch=64` 后单独重放策略成功，生成义务与包内版本逐字一致，未改证明或扩大白名单。

随后从另一个空目录运行：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir runs/c018-check-fresh-02
```

最终结果及逐项未闭合义务见本节后续实测记录和该目录的 `status.json`。即使已实现的子检查全部成功，完整 C 合同/调用闭包/公开观察函数未完成时，仍为 rc=3、partial=true、passed=false、whole_kernel_verified=false。不能用延长 timeout 把当前部分包变成完整证明。

补充的独立 helper 检查：已将有限反例纯地址域 `cex_valid` 的证明改为先按 tap 形状选择正确地址，再做地址成员检查，避免在错误地址候选上展开浮点内存映射。`diagnostics/c018/SourceWitnessValid.v` 在本轮 fresh 数学依赖上普通 coqc 编译成功，命令、源哈希与 rc=0 记录在同目录 `SourceWitnessValid.status.json`；Print Assumptions 仅为上述四项 STANDARD 数学公理。这个新增 helper **不在正在运行的冻结 pkg 候选中**，不与其 VC 通过数拼接为新全包证书；它证明纯几何/可读域，不证明 typed 堆所有权的非空性。原超时候选与失败记录仍保留。

代表性失败公式、函数义务名、原始日志和完整 coqc 命令已整理到 `diagnostics/c018/packets.json`，其 `.v.txt` 文件仅摘录相关定义，不包含伪造的闭合证明。后续应从最终 fresh 运行的 pending 清单继续，不必重做已固定的 C-018 范围裁定或原版差分反例。

### 最终 fresh 实测记录

`runs/c018-check-fresh-02/status.json` 已结束：**rc=3，466/571 项 VC 通过，105 项未闭合；partial=true、passed=false、whole_kernel_verified=false，无检查器执行错误。**

| 配置 | 实际生成 | 本轮闭合 | 未闭合 |
|---|---:|---:|---:|
| NEON | 241 | 223 | 18 |
| RVV VLEN128 | 110 | 81 | 29 |
| RVV VLEN256 | 110 | 81 | 29 |
| RVV VLEN512 | 110 | 81 | 29 |

8 项已实现的子检查通过：身份/统一库、原件 C/QEMU 重放、规则改写、策略义务重放、kernel 声明合同逐字比较与变异、19 个数学/内存模块重编译、STANDARD 公理审计、四份 C 单元的完整符号执行。完整 C 功能合同、更广义跨单元合同/调用闭包、有效堆 witness 和公开 spec 证明仍为 false，不签发整核成功。

此前尾部定向成功的 `test_neon_partial_solve_wit_95/96/97` 在此批次达到 30 秒 tactic 限时；`partial_solve_wit_98` 也达到该限时。保持本轮真实失败结果，未用低并发局部成功覆盖。超时不构成公式为假或 kernel bug 的证据。

完整未闭合 ID、错误类别与日志路径见 [PENDING.md](diagnostics/c018/PENDING.md)；机器可读清单见 [fresh-summary.json](diagnostics/c018/fresh-summary.json)，每项完整命令与退出码见 [VC status](runs/c018-check-fresh-02/vcs/status.json)。本报告的 466/571 只来自这一份冻结候选的完整运行，没有跨候选拼接。

105 项未闭合结果中，25 项达到 tactic 限时，80 项是未闭合目标或策略失败；不能将任何一类直接判为原件反例。这里的主不等价证据仍来自封存的原件 C/QEMU 反例与已检查的有限数模型定理。

另一个独立修复已被核对：`diagnostics/c018/AddressZeroChecked.v` 对 fresh NEON 接口中的 `test_neon_entail_wit_2_2` 给出直接的纯断言推导，显式使用保留下来的 zero sentinel 等式，coqc rc=0，STANDARD 公理审计通过。源哈希和完整命令见同目录 status.json。它为继续修复其余 zero 分支提供已检查的模式，但未改动冻结的 pkg 候选，因此最终全包统计仍严格保留 466/571。

最后一项旧的有效性候选诊断已按预设 1800 秒上限结束，rc=124；其终态保留在 `runs/c018-coq-04/SourceWitness-attempt*.json`。该候选不属于最终冻结包的构建，也未替代后来单独通过的 `SourceWitnessValid.v`。本轮最终全包检查和所有有界诊断现均已取得终态。

## MSG-continue 续作

继续整核证明，未发现需要新条件、新公理或缺失 intrinsic/规则的阻塞。第一组整合完成：NEON `entail_wit_2_1..2_8` 现全部通过 Coq 与公理审计（`runs/continue-address-01/status.json`，8/8）。修正纯证明中的地面地址乘法表示，保留分支等式，不改变 Require 或函数体。具体反例域引理已纳入 `pkg/proof/coq/SourceWitnessValid.v` 并重编通过。

正在处理 RVV 的像素推进与窗口地址连接。这里需要从已经拥有的 typed 输出单元推出地址范围，再用于 64 位地址截断等式；这是现有堆所有权的逻辑后果，不是新增调用前提。随后继续循环进展和算术观察桥。

续作阶段进展：新增的 `ArithmeticBridge.v` 已核对单 NaN 表示下的加/乘交换，再连接到统一 NEON 库的位编码关系；FMA 乘数交换、NaN 保持、min/max 的观察关系保持均通过检查。`NeonLaneBridge.v` 与 `NeonRegisterBridge.v` 已把两值算术合同的逐 lane 选择组合到原版 NEON 运算顺序，未排除 NaN。这里的 nb_range 是所有 fp32 编码自动满足的 32 位整数范围，不是有限数值条件。

`OutputProgress.v` 的单元/连续写回关系保持与像素进展、`ChunkProgress.v` 的可达动态分块进展均已普通 coqc 检查；`HeapBounds.v`、`OutputAddress.v` 从现有 typed 输出所有权推出截断地址连接，无新增 Require。`ArrayLanes.v` 连接统一库加载与有限地址映射。正在将这些基础引理用于剩余实际 C 义务；NEON 下一像素指针表义务已由独立候选检查通过，最新候选批次记录于 continue 系列目录。

续作语义桥阶段：`NeonBlockModel.v`、`NeonStoreBridge.v`、`NeonProgress.v` 已把 packed4 地址、统一库四个算术关系与完整四元素写回连接到 A_progress；`RvvRegisterBridge.v`、`RvvStoreBridge.v` 的逐 lane 三 FMA/加载桥已检查，正在扩展完整动态 VL 写回进展。`IntegerBridge.v` 显式连接 C 的 Z.rem 与模型的 Z.mod。所有已完成模块使用普通 coqc 检查，未加调用前提或公理。

实际 C 候选新增通过：NEON 下一像素指针义务（continue-neon-windows-04）、尾部窗口选择（continue-tail-06）、RVV128 初始像素寄存器不变量（continue-rvv-init-07）。这些定向结果不替代完整 fresh 571 项统计。名称含 diagnostic 的目录用于打印目标，其中 Abort 文件不提供 Qed 证据；最终门禁只接受完整声明及其 Print Assumptions。

运行环境一度出现工具命令排队、简单回显也挂起。中断自己的挂起诊断后恢复；该命令未产生源文件，不计作 Coq 证明失败。随后语义桥重编译取得明确 rc=0，继续有界诊断。

续作实际 VC 阶段：NEON 四通道主循环写回 `entail_wit_4`（continue-neon-block-03）以及余数 1、2、3 三种尾部写回/像素推进 `entail_wit_11_1..11_3`（continue-tail-07）均取得 Qed 与 STANDARD 审计通过。RVV 的下一像素表/偏移义务 `entail_wit_5` 在 VLEN128/256/512 全部通过（continue-loop-01）。RVV 完整动态 VL 写回引理 `rb_pixel_step` 已检查；接入管线循环的算术关系已成立，正在核对空间帧的等式归一化。仍未签发完整 C 证明。

续作 NEON 完整义务重放：`runs/continue-neon-all-02/status.json` 在冻结的 continue-neon-coq-02 依赖上，以 jobs=32、每文件 120 秒/16 GiB、tactic 30 秒完成 **241/241** 项义务及逐项 STANDARD 审计。旧四项尾部内存超时在本轮均通过；未提高时间或内存限额。该运行仍是单 profile 诊断，rc=3、partial=true，不能当成整包 rc=0。正在检查 `Module Checked : VC_Correct` 的组装。

RVV128 管线循环 `entail_wit_7` 已在 `continue-rvv-store-03` 给出完整 Qed；从实际 dw_output 所有权推导地址范围，再连接三 FMA 写回，不增加 Require。空间帧新增转换仅统一定义上相等的断言，仍由 Coq 检查。VC 诊断 runner 已加固：包含 Abort/admit、缺 Qed 或缺 Print Assumptions 的文件直接拒绝，避免打印目标的诊断文件被误计为证明。

NEON 完整函数合同阶段已完成：`runs/continue-neon-all-02/neon/Final.v` 的 `Module Checked : DwconvNeon.kernel_goal.VC_Correct` 经 coqc 返回 **rc=0**，完整命令与 146.73 秒实测耗时见 assembly-status.json；包含全部 241 字段和已检查的内存策略。此前两次环境诊断被中断的组装未作为成功证据。新 assembler 将后续审计合并为覆盖全部字段的单个合取证明以避免重复遍历共享依赖。

`continue-rvv-rows-02` 中三种 VLEN 的管线写回 entail_wit_7 均通过；同轮其余 24 个输入行分支未闭合，正在依据局部公式修复，未将它们计入成功。整包仍未完成，原 C/Require/算术次序均保持不变。

续作 RVV 最后阶段：continue-rvv-memory-02 的 8 项（最终块 entail_wit_9 及 7 个内存义务）全部 Qed、STANDARD 审计通过。修复复用了 W22 gen_lists，在纯断言之后对寄存器内容泛化，避免空间匹配反复展开三 FMA 长列表；未提高限额、未新增 intrinsic 合同。四 profile 的 571 项统一重放及 VC_Correct 组装已启动（continue-all-vcs-03）。

typed witness 的复用核查找到 W29 f32vclamp 的具体字节堆构造。它将 min/max 的前端字段地址布局显式作为表示前提；本任务沿用这种可见的 source-to-model 边界，不增加原 C 函数 Require，不引入字段布局公理。新 witness 将包含真正的 params 两个 float 单元、指针表、输入/权重、两个独立输出，避免把早期只有 28 个读单元的纯模型例子误当作完整 C 调用者。

四配置函数合同统一重放完成：`runs/continue-all-vcs-03/status.json` **571/571**，NEON 241、RVV128/256/512 各 110。四份 Final.v 的 `Module Checked : VC_Correct` 全部 coqc rc=0，完整命令见 assembly-status.json；聚合覆盖所有字段的 Print Assumptions 审计通过，见 assembly-assumptions.json。没有跨候选拼接，也没有放宽原 C Require、arith 顺序或内存范围。此时整核 C-to-own-model 义务已闭合，包级 caller/witness/refutation 门禁仍在完成中，尚不签发整包 rc=0。

### 整合后的调用者与公开反驳

`continue-pair-proof-08` 的三份调用者全部通过：各 6 个实际 C 义务、完整 Checked 模块、从 QCP 实际首调用前件提取的 32 条纯前提和空间前提、176 字节具体堆，以及从实际公开返回后件提取的反驳定理。`actual_c_counterexample` 给出入口可满足而公开后件对所有后态均不可满足；`cw_data_finite` 另外证明 witness 的全部输入、权重和参数单元均有限。

公开 `spec.c` 采用 W27 的反驳格式：Ensure 同时列出两侧已经证明的具名结果关系和待检验观察关系。相同 C 调用体在 `proof/pair/` 证明具名结果合同；实际公开后件在 Coq 中被反驳。成功结论是原版不等价，绝不标记公开等价 Ensure 成立。合同审计验证公开/具名调用体的 C token 相同，callee 完整签名合同逐字相等，调用者前提恰为两侧完整域的交集；额外的删改观察、错接模型、漏接 DB 输入及放宽通道数变异均被拒绝。

具体堆包含 3 个 8 字节指针、28 个读数据 float、两个各 4 float 的独立输出、2 个参数 float，共 176 字节。字节模型所有权已由 Coq 构造；字段地址 0/4 作为 W29 同型的显式前端表示参数保留，未增加公理或改变原函数 Require。`continue-layout-01` 用原件差分同一套钉住的 AArch64/RVV 编译器验证 pointer=8、float=4、min/max 偏移0/4、params大小8。该表示边界以及 QCP 偏正确性/统一库 FP 环境仍在 ledger 和 README 中可见。

空目录最终门禁首轮 `final-original-inequivalence-01` 在静态审计处返回 rc=1：生成的策略接口义务签名被误分类为证明公理，尚未开始证明重放。已针对该唯一接口单独检查其模块签名，随后仍要求 fresh StrategyCheck 字节相等及 CheckedMaps 完整实例化；证明源的禁公理和全链路 STANDARD 审计未放宽。修正后的空目录门禁在 `final-original-inequivalence-02` 运行，包内 721 个文件已冻结。

复用补充：除统一库全部 intrinsic 合同外，直接复用/轻改了旧 dwconv/vadd 的有限堆与空间帧、W22 的寄存器泛化、W29 的字节堆构造（219行通用部分）和 W27 的公开反驳结构。整体节省工作量粗估约30%（非计时统计）；新工作主要是原版两种运算次序的算术观察桥、动态分块/像素进展、全部实际 C 义务、有效堆和端到端门禁。未实施 Bopt 修复变体。

最终门禁第二轮 `final-original-inequivalence-02` 的 54 个依赖全部 coqc rc=0；随后日志审计把 Coq 的 `Warning:` 误读成公理名，且 finally 的身份检查被生成的 `.lia.cache` 变化覆盖。已精确排除诊断标签 Warning（不放行任何公理名），保留 prior_error；算术缓存不属于源码清单，子进程统一在本轮 run-dir 执行。新一轮 `final-original-inequivalence-03` 从空目录完整重放，库/工具/原件/所有证明源仍受哈希约束。

`final-original-inequivalence-03` 已完成 54 个依赖的从空目录编译（全部 rc=0），STANDARD 审计，以及四份实际 C 的 fresh QCP 生成、字段清单比较和接口编译。正在统一重放 571 个内核义务；接口阶段单独 rc=3 是明确的非完整证明状态，不用它替代最终验收。

第三轮 fresh 门禁 `final-original-inequivalence-03` 返回 rc=3：563/571，8 项均为内部 `timeout 30` 超时（NEON 5 项，三个 RVV 各同一项）。无其他错误，无义务被计为通过。候选生成器及 571 个证明的内部 tactic 上限统一改为90秒；外层每进程120秒/16GiB、32 workers 完全不变，仍低于允许资源预算。先在 `continue-cold-timeout-01` 重放这8项，再从空目录进行第四轮全链路门禁；不导入旧算术缓存。

`continue-cold-timeout-01` 的8项全部 coqc rc=0，耗时50.6–56.6秒；证明和公理审计通过，确认30秒内部上限不足。第四轮从空目录 `final-original-inequivalence-04` 启动，维持外层120秒/16GiB与32 workers，包身份重新冻结。

第四轮 `final-original-inequivalence-04/vcs/status.json` 已达到571/571，全部本轮源码重编译与 STANDARD 审计通过；其中 NEON241、RVV128/256/512各110。该子阶段按设计仍返回rc=3，不提前签发整包成功；正在组装四份完整 Checked 模块及三配置 caller/witness。

## MSG-continue 最终交付（本轮新验证）

命令：`python3 pkg/proof/check.py --jobs 32 --run-dir runs/final-original-inequivalence-04`。该目录在启动时为空，最终进程退出码0；[status.json](runs/final-original-inequivalence-04/status.json) 的14项门禁全部为true，`partial=false`、`passed=true`、`whole_kernel_verified=true`、`pending=[]`。本轮没有拼接其他目录的编译结果，末尾身份检查再次校验冻结源码。

- 统一 intrinsics-v1.1 的245个钉住文件和工具身份检查通过。54个依赖模块本轮重新编译，STANDARD 公理审计通过，无新增公理，无禁用字段地址反演。
- 四份实际 C 单元 fresh QCP：NEON241、RVV128/256/512各110，共571/571。四份 `Module Checked : VC_Correct` 及覆盖全部字段的聚合 Print Assumptions 检查通过；见 [assembly-status.json](runs/final-original-inequivalence-04/vcs/assembly-status.json)。
- 三份同体调用者各6项，共18/18；三配置的具名结果合同、176字节入口堆、`actual_c_counterexample` 与 `actual_public_post_impossible` 全部本轮编译通过。见 [pair/status.json](runs/final-original-inequivalence-04/pair/status.json)。公开等价 ModuleType 没有被实例化为真；验收的是原版不等价。
- 原版 C/QEMU 的101个冻结用例在门禁内重新执行；两种架构的实际交叉编译器布局检查、规则生成拷贝及合同相等/负向变异检查通过。原始 A/Bopt、cex/expected.json 均保持原哈希；未修改运算次序，未实施修复变体。

有限反例的核心为4通道、1输出像素：bias=2^24，三项乘积依次0、-2^24、1，clamp边界为±2^25。A输出0，Bopt输出1；三个固定VLEN均成立。全部具体读数据及参数有限；无额外“仅有限浮点”内核前提。具名模型证明覆盖各自完整合同输入域。

条件与边界：沿用用户已批准的 C-018，不覆盖原地调用；RVV固定VLEN128/256/512、e32m4，动态VL函数满足统一库条件。采用ledger列明的FP环境和QCP偏正确性合同。具体堆反驳将 `dw_param_min_addr(512)=512`、`dw_param_max_addr(512)=516` 保留为W29同型的前端表示参数，并由两种实际编译器的ABI静态检查交叉核查；它们没有变成新公理，也未加入内核Require。该结果不是脱离这些模型/表示边界的无条件ISO C或汇编全正确性结论。XNNPACK默认3p8c与本任务3p4c的dispatch区别仍按前文保留，不声称默认operator存在本例缺陷。

复用与新增工作见上文，节省工作量粗估约30%（非计时统计）。所有失败/部分运行及其命令均保留：final-01接口分类、final-02日志与缓存隔离、final-03内部tactic超时；8项定向重试全部通过后，final-04完整重放成功。内部tactic90秒、外层Coq进程120秒/16GiB、32 workers，未通过提高进程资源上限获取成功。

需要监督者：**无新增条件、公理、intrinsic或规则申请；无需代跑长任务。** 原版不等价为主结果；Bopt修复仍仅为候选方向，没有作为本次交付的已验证变体。
