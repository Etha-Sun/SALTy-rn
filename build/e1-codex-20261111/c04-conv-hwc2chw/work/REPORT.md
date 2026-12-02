# MSG-38：完整符号堆、实际入口与 helper 已闭合；正式长门禁交监督者

已完整读取 MSG-38 及当前 E1-COMMON，并按批准扩展继续。MSG-37 报告、请求和 ledger 分别保存在 `development/38a/REPORT-before-MSG38.md`、`REQUEST-before-MSG38.md`、`ledger-before-MSG38.json`。

## 结论与交付状态

原始 A/Bopt 不等价：有限求和顺序导致既有原 C/QEMU 反例中 A=0x00000000、Bopt=0x3f800000，VLEN 128/256/512 均保留。没有修改 A/B 原版 C、重排浮点计算、引入修复变体或缩小它们的通用合同域。

本轮已完成完整符号只读映射及输出堆、三档实际 originals_differ 完整 Require 非空见证、三档新比较器全部 VC，以及普通 helper 在实际调用点的闭合。它们已接回原 A/三档 B 的已检 VC 单元，三条新联合调用推导编译和 STANDARD 审计通过。原 MSG-33 每档 4775 字段覆盖保留：A 1577+23、B 3120+23、新比较器 30+2。96 个联合审计块中只重编译替换比较器的三个第 0 块，其余 93 个结构和依赖结果复用，不重做已通过工作。

`pkg/` 现已集成全部源码和完整门禁入口；**两次正式完整门禁尚未执行，不宣称正式交付 rc=0**。当前汇总为 partial rc=3，见 `development/38a/result.json`。停止原因是下述单次超过两小时的完整运行，需要按指示交监督者执行。

## 批准的模型前提与完整见证

`pkg/spec/CounterexampleWitness.v` 和三档比较器 C 规格均标记 `[VEKTO-M-field-distinct]`：两个实际 `eval_addr_expr` 字段地址均满足 `isvalidptr_float`（非负、四字节范围在地址上界内、4 字节对齐），且两段 4 字节区域不重叠。未指定字段偏移，前提只用于 originals_differ 见证；A/B 通用合同不含此扩展。ledger 已登记批准来源、精确形式及范围。

完整见证不再假定符号字段避开固定数据地址。`SymbolicData.v` 从三组互不重叠的数值缓冲区中选择一组，证明两个字段总有一组可避开；参数窗口的两个数值单元与符号字段合并去重，避免重复所有权。params=4 是见证自由选择的参数值，不是 min/max 字段地址、字段偏移或任何 ABI 公理。

`FiniteHeap.v` 复用 c02 的字节编码、float 存储引理，证明任意有限个有效、地址互异的 float 单元可构造字节堆。`HeapWitness.v` 给出完整 `ro_data F ** out_data W O` 非空性；`Domains.v` 证明所有输入域、B 前缀、输出布局与所有权条件。`Numerical.v` 对三种缓冲区布局逐一证明原顺序的 A=0/B=1，不依赖附加字段映射尾部或初始输出状态。

`ActualEntry{128,256,512}.v` 连接 QCP 实际新生成入口：保留各档 **全部 16 项纯前提** 及原读写堆，并证明与符号 Require 逐项等价和完整非空。门禁再次从生成目标提取 16 项前提并逐项比对，不以删减后的模型条件代替入口。新比较器只改变见证及证明注释，三档可执行 C token 流与旧比较器相同；A/B 的调用声明仍与已证函数体合同一致。

## 普通 helper、合同与差分检查

- 直接从钉住的 XNNPACK `src/xnnpack/math.h` 提取 `doz`、`is_po2`、`round_down_po2` 原函数体，14 个实际 QCP VC 全部编译通过。doz 覆盖任意参数；后两者在实际调用使用的 q=4 上验证，门禁检查原 A 的全部 round_down_po2 调用均为该实例，未加强 kernel 输入合同。
- 新 harness include 原 XNNPACK 头及工具生成的 NEON/RVV 头，执行真实标量函数体、NEON copy 宏、两种 RVV copy 函数体，没有重定义它们。O0/O2、QEMU 7/11、三档 RVV VLEN 共 16 配置通过；RVV 覆盖每个非零活动长度并核对原始位值。
- 六组 A/B 整函数签名及 With/Require/Ensure 比较通过，36 个独立变异被拒绝；77 组实际调用 intrinsic 合同与统一库逐字规范化比较通过，相应变异均拒绝。三档新比较器 90/90 VC 和三个完整 VC_Correct 通过。
- 原 C/QEMU 反例及数值 sweep 在门禁预检中重跑，未改 sealed expected；编译前提继续检查 `-ffp-contract=off`、`-fno-fast-math` 等。未进行内存实验。

## 可搬移检查与最终源码包

只复制 pkg 到 `/tmp/c04-MSG38-pkg-only-01`，不复制 work/impl、development 或历史 runs 后：

1. 新见证/helper/比较器及完整依赖闭包 **140/140 模块从源码重新编译通过**，所有预期 Print Assumptions 块通过当前 STANDARD。未复用旧编译对象。归档：`runs/38a-new-closure-relocated-01/`。
2. 该搬移包的执行预检通过，包括重新 lowering、合同/变异检查、helper 实体和原 C/QEMU 运行。归档：`runs/38a-package-preflight-relocated-01/`。
3. 最终包新增实际入口条件与完整 VC_Correct 覆盖独立审计后，`runs/38a-final-contract-entry-audit-01` 和最终 `runs/38a-package-preflight-final-02` 再次通过；后者绑定其 check.py、ledger 和源码 manifest 哈希。

最后仅补全了大 Coq 目标/组装模块的超时分类，并重新钉住代码；最终语法、文件哈希、完整 VC 覆盖及 96 个审计根检查通过，记录为 `development/38a/final-seal-validation.json`。Coq 源码 manifest 与已搬移重放版本逐字相同；没有把这次配置检查计作执行或正式门禁。

以上均明确为 **partial rc=3**，不是要求的两次完整正式门禁。新的短闭包复检入口为 `proof/review_new_closure.py`，执行预检为 `proof/check.py --preflight-only`；它们不能返回正式成功 rc=0。

包内冻结 11611 个 Coq 源码模块（正式运行按根依赖选取）、八个实际带注释 C 单元及策略、原始 C、批准的 v1.21 lowering 工具和新 runner。没有封装 .vo 等旧证明对象。完整 runner 将重新生成八个 C 单元、精确比较冻结目标（A 只做已记录的策略命名空间归一化），再重新编译全部根依赖并审计。包内运行文件无工作目录绝对路径；不执行且含历史绝对路径的旧工具签收元数据未随包携带，其原哈希保存在 ledger，原文件仍在 development/24b；实际工具和配置字节保持批准哈希。

## 需要监督者：两次正式完整长运行

请在当前 work 目录执行已准备的命令：

```sh
python3 development/38a/run-formal-gates.py
```

该脚本依次执行（第一项必须 rc=0 才执行第二项）：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir runs/38a-formal-empty-01
# Copy only pkg to /tmp/c04-MSG38-formal-pkg-only-01, then:
VEKTO_REPO_ROOT=/srv/home/yuechunsun/tools/lean python3 /tmp/c04-MSG38-formal-pkg-only-01/proof/check.py --jobs 32 --run-dir /tmp/c04-MSG38-formal-relocated-run-01
```

脚本会拒绝覆盖已存在目录，保存完整命令/返回码到 `development/38a/formal-gates-status.json`。每次 check.py 接受空运行目录，只有全部正式阶段成功才可 rc=0；任何失败或 preflight 都保持 partial。并发配置 jobs32，每进程 64 GiB；coqc 字段 900 秒、目标 2700 秒、组装 1800 秒，QCP 按单元最多 14400 秒，均保留 kill-after 10 秒。

长任务依据：历史 B128 单次 QCP 为 **8262.556 秒（约 2 小时 18 分）**，B256/B512 分别约 7197/6995 秒；三档 B 9523 个源码模块的历史 coqc 进程墙钟之和约 305076 秒，按 32 并行折算约 2.65 小时，尚不含 A 和其他阶段。这是运行量估计，不是新门禁已执行的证据。因此依 MSG-38/E1-COMMON“超过两小时命令交监督者”，本轮不自行启动两次完整运行。

若两项均通过，才能把整包状态登记为正式“不等价，有形式推导”。当前没有新模型、库或工具裁定请求。

## 复用、重试与成本

复用原 A/B 全部已检源码闭包、23 条策略及原跨单元审计结构；不重做数千个已通过的 kernel 字段。复用 c02 HeapWitnessBase 的通用字节堆部分，没有复用其数值字段 ABI 前提或旧 intrinsic 合同。新增符号选址/去重/有限堆/完整入口/数值布局证明、helper 原体 VC、三档比较器和包门禁。复用避免重新开发约 1.1 万个原闭包模块；未做无复用对照，不虚报精确节省比例。

所有局部失败、命令、返回码和日志保存在 development/38a 的 pilot/batch 子目录及 runs/38a-*。按报错分别修正记号作用域、显式类型/列表成员、整数转换、Forall_app 分解和比较器借还步骤；一次 firstorder 及一次不收敛的重复应用已中断，改用明确结构证明。另一次大目标文本 diff 已中断，改用精确哈希及已记录命名空间替换比较。旧模型对象因导入校验不一致，换用规范闭包的同一组对象后重新编译全部新证明；最终 140 模块独立源码重放消除了该依赖复用边界。没有战术级 timeout、Admitted 或新公理。

命令与验证时间见各 status；平台 token、累计订阅成本无法可靠取得，记未知。性能未测；没有 kernel 代码变化，未声称新性能结果。
