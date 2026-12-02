# c19 f32-vadd：新服务器重做记录

## 结论（完整验收与搬移复检均通过）

原版 A 与 Bopt **逐位不等价**，根因是 NaN payload 传播与 canonical NaN 的差异。固定来源分别是 SALTy-rn@be16280c7 和 optimized-rvv-kernels@80feb4564。冻结文件的 Git blob 已与 pairing-raw.json 核对。没有修改 A/Bopt，没有修复变体。

最小执行反例：batch=4，有效输入 A[0]=0x7fc01234、B[0]=0x3f800000。NEON 输出 0x7fc01234，RVV 输出 0x7fc00000。两个 QEMU 版本、三种 VLEN 都复现；输入输出为分离数组，NEON 额外可读 cell 已提供。这是逐位反例，**不是**旧包“数值相等或双方 NaN”观察关系的反例，也不单列为新的 XNNPACK bug。

条件版目标为 C-017b/C-018 下，VLEN128/256/512 的整核 C 层部分正确性与等价性。三种 VLEN 的整核、比较器及组合调用已在空目录完整门禁中闭合，共 273 个义务，rc=0。只复制 pkg 的搬移复检同样通过，rc=0。

## 条件与范围

- [VEKTO-C-018] 两个输入与两个输出缓冲区两两不重叠；不覆盖原地调用。
- [VEKTO-C-017b] `add_ok` 要求每个有效元素的两个输入和加法结果无 NaN。Inf、有限数溢出到 Inf、±0、次正规数仍保留。padding 不受无 NaN 条件限制。该条件采用本批第 6 节既有 NaN 裁定，不修改源码。
- 与历史 f32-vadd 规格一致，每个输入以 `FloatArray.full` 提供 n+3 个 float cell；输出各提供 n 个 cell。没有扩展到 `mixed_full` 的未定义 padding 版本。A 的尾部最多使用额外三个 cell；可读范围仅做代码分析，没有做触发内存访问异常的实验。
- LP64、小端、binary32 RNE，NEON FZ=DN=AH=0，RVV frm=RNE，SEW32/LMUL4。固定三种 VLEN，不声称任意 VLEN。
- `-ffp-contract=off`、`-fno-fast-math` 写入 ledger，并检查实际差分编译命令。
- 结论依赖冻结统一 intrinsic 合同；QEMU 差分是有限忠实性证据，不是 ISA 精化证明。规则工具的语义保持可靠性同样属于 source-to-model 可信边界，规则说明与原版/生成版有限差分不等于通用改写定理。终止性与 fflags 不在形式化结论内。

## 复用与新写

统一库 v1.7.3 与其 MANIFEST-v173.json、规则工具整体均放入包并逐文件钉住 SHA256；未在包内定义或改写 intrinsic 合同。c14 的比较器、数组策略、比较器内存证明、差分生成器和门禁结构已复用；c18 的浮点加法交换律已复用；W13 的 fsep_apply 已复用。旧 f32-vadd 包只作为规格/证明结构参考，未继承 B0 的证明结论。

新写二元加法 lane 桥接、块与数组拼接引理、Bopt 双缓冲不变量、NEON 尾部/循环义务、组合调用规格、原版执行差分和可搬移 runner。粗估复用省去约 50–70% 的基础设施与规格搭建工作；这不是受控成本实验，不能据此声称已测得的加速比。

## 证据与运行

- `difftest-dev/status.json`：原版与 RVV lowering，14 组执行，每组 97,152 个 lane；每个 RVV 原版/生成版对应 NEON 有 31,849 个逐位差异，均为双方 NaN。非 NaN 输出差异为零。生成版与同 ISA 原版逐位一致。
- `intrinsic-dev/status.json`：19 个模型检查文件，两个变异负控被拒绝。来自新运行，不是历史 checker 记录。
- 合法条件域的执行见证：`gate-run/difftest/neon-72.out` 中 `1 1 0 80000000 80000001 80000001`，即有效元素 −0 + 最小负次正规数；输出无 NaN，数组相互分离且 padding 可读。Coq 的 `spec_witness` 另给全零数值域见证。
- `pkg/proof/coq/Counterexample.v`：统一库层面的 NaN lane 反例；C/QEMU 复现单独保存在差分运行中。
- `pkg/proof/check.py`：空目录重建库、策略、生成 VC、每条证明、VC_Correct 闭合及 Print Assumptions 白名单检查。部分运行返回 3，不会以 rc=0 交付。

## 重试与纠正

1. 直接以平台 NEON 头做 X-C lowering 遇到 R31 对平台内联实现的拒绝；改用已批准模板的 parser-only 预处理路径后成功。没有人工 C 兼容补丁或工具改动。
2. RVV 初始化的不变量显式给出已输出长度表达式，避免 QCP 在资源匹配时猜测存在变量；仅调整证明注释。
3. 字符串/list scope、商余数关系、空数组和相同数组不同算术长度，改用显式引理与逐义务脚本处理。通用 tactic 未能解决的义务转为手写；auto/auto2/auto3 的失败日志及各轮汇总保留，没有战术级 timeout。开发 manual1/ 的个别逐义务日志被后续尝试覆盖，完整失败命令与耗时无法全部恢复，记为“记录不完整”；最终验收采用独立空目录，不覆盖记录。
4. 反例闭合与 witness 的初版 tactic 不完整，分别改用确定的闭合证明与显式拆分。
5. `model-stage/` 为部分运行，反例初版 tactic 未完成，rc=3。
6. `final-run/` 在审计文件名含 `-` 时被 Coq 拒绝，rc=3；已修正为合法模块名。该失败属于 runner，不是整核数学反例。

## 需要监督者

暂无新增 intrinsic、工具规则、源码修复或新公理申请。请按用户既有 NaN 裁定登记原版逐位差异与条件结果。

## 性能

本轮未测性能。两侧生产源码保持原样，lowering 仅用于验证；不声称新的性能收益。

## 成本

本轮从 2026-11-29 10:28 UTC 开始。实际命令、耗时、资源上限与子进程 maxrss 见各次 status.json；已有失败与重试记录一并保留，但上述开发重试日志有缺失，不能据此计算完整累计命令耗时。当前接口没有提供可可靠读取的本会话 token 总数，待监督者从 CLI 成本台账汇总，未填造数值。

首次完整运行的 `getrusage` 子进程最大 RSS 约 1.91 GiB；这是最大子进程读数，不是瞬时聚合内存。QCP/Coq 的进程内存上限分别为 64/32 GiB，最终配置 32 路并发。

## 最终验收

首次完整验收：`python3 pkg/proof/check.py --jobs 32 --run-dir gate-run`，rc=0、passed=true、partial=false、whole_kernel_verified=true，耗时 635.496 秒。

`gate-run/status.json` 记录全部命令；其中 60 个 NEON、3×50 个 RVV、3×21 个比较器/组合义务共 273 个，均通过 VC_Correct 与 Print Assumptions 白名单检查。19 个 intrinsic 模型检查文件通过，两个模型变异负控被拒绝；合同逐字比较和前/后置条件变异检查通过。原版、两侧生成版在 QEMU 7.2.0/11.1.3、三种 VLEN 的 16 组差分中一致地复现 NaN 位差异；生成版与同 ISA 原版逐位一致。

搬移验收：只复制 pkg 到 `relocated/pkg`，执行 `python3 relocated/pkg/proof/check.py --jobs 32 --run-dir relocated-run`，rc=0、passed=true、partial=false、whole_kernel_verified=true，耗时 658.293 秒。

附加策略假设审计：`python3 audit-strategies.py`，两次新运行中的 25 条策略可靠性证明均通过 Print Assumptions 白名单检查，rc=0；完整命令与结果见 `strategy-audit-status.json`，各运行目录保留 `all_strategy_assumptions.v/.log`。

交付复核：原包与搬移包全部 661 个钉住文件及 ledger 逐字一致，外部工具哈希未变。汇总见 `DELIVERY-STATUS.json`。定稿时间：2026-11-29T11:27:10.307200+00:00。
