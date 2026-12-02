# c24 / E1 f32-vsqrt 重建报告

## 结论

原版 A 与最终 Bopt 逐位不等价，已在原始 C/QEMU 执行中复现 NaN payload 差异。没有修改生产源码，没有修复变体。条件版采用用户既有 C-017b/C-018，在下列内存与浮点环境前提下，VLEN128/256/512 的整核 C 层部分正确性与相同输出列表已验证。

**已完成：原路径完整门禁 gate-run3/ 与 pkg-only 搬移完整门禁 relocated-run/ 均 rc=0、passed=true、partial=false、whole_kernel_verified=true。** 每次均新生成并闭合 198 条整核/组合义务，重新执行本题差分及 v1.7.4 库门禁。gate-run/、gate-run2/ 保留失败证据。

## 原版差异与 L1 分析

单元素执行反例：batch=4，有效输入 0x7fd77afd，NEON 输出 0x7fd77afd，RVV 输出 0x7fc00000。差分记录中的标识为 `48 1 0`。两版 QEMU（7.2、11.1.3）和三种 VLEN 均复现。输入与输出是独立数组，输入提供额外三个已定义 float cell。另有 signaling NaN 0x7f800001 → NEON 0x7fc00001 / RVV 0x7fc00000；该 lane 反例在 Coq 模型中也已计算验证。

本轮每组 97,152 个有效 lane，原版及生成版共 16 组执行。每个 RVV 配置相对 NEON 有 6,523 个逐位差异，全部为双方 NaN；测试集未发现非 NaN 输出差异。同 ISA 的原版与工具生成版逐位相同。这是有限测试结果，不能代替整核证明，也不是旧的“数值相等或双方 NaN”观察关系的反例。

L1：XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`（所引用文件无本地改动）的固定工作树 `src/operators/unary-elementwise-nc.c:230` 选择 f32 sqrt config；`:754–802` 的 setup 检查类型、状态并转交输入输出指针（`:794/797`），不扫描元素排除 NaN。`src/configs/unary-elementwise-config.c:2077` 注册 NEON sqrt u4。`test/unary-ops.h:452–471` 的正数随机测试域及忽略 NaN/Inf 的支持域是测试策略，不能作为运行时强制输入前提。没有据此声称 NaN 反例不可达。按本批第 6 节及既有 C-017b 裁定处理，不修改 NaN 传播，不新增 bug 类别。

## 条件、规格与边界

- [VEKTO-C-017b] `sqrt_ok` 对有效输入排除 NaN、负非零值，并要求标准 sqrt 结果不为 NaN；保留 ±0、所有正有限数（含次正规数）和 +Inf。它明确登记为缩小的条件结论，并非声称上游保证所有输入满足。padding 不受数值条件约束。
- [VEKTO-C-018] 输入与两个输出区域分离；不覆盖原地调用。
- [VEKTO-C-candidate] 可读 padding：输入 `FloatArray.full` 提供 n+3 个已定义 float cell，输出各 n 个 cell。A 尾部始终读四个 float，最多额外读三个；只做代码分析。XNNPACK `include/xnnpack.h:23–32` 要求调用者提供 XNN_EXTRA_BYTES（非 Hexagon 为 16 字节），支持可读 padding；本规格沿用历史包已定义 padding 的模型，不扩展到未定义 padding。
- LP64、小端 binary32，RNE；NEON FPCR.FZ=DN=AH=0，RVV frm=RNE。真实执行读寄存器检查默认模式。编译用 `-O2 -ffp-contract=off -fno-fast-math -static`，门禁检查实际命令包含这些参数。
- RVV 固定 SEW32/LMUL8，三种 VLEN；不声称任意 VLEN。流水结构及整寄存器 copy 均保留。
- spec.c 的 equivalent 直接在 Ensure 中保证两个输出均为相同 sqrt_values 列表；不是仅凭返回常量 1 判定等价，也没有放宽成“双方 NaN 即相同”。
- 结论依赖统一 intrinsic 合同的 ISA 解释与规则工具语义保持；有限 QEMU 差分是忠实性证据，不是 ISA 精化或编译器正确性证明。形式化结果是 C 层部分正确性，不包含终止性、fflags 或性能结论。

## 复用与版本

使用只读统一库 v1.7.4，包内保存完整源码依赖副本；MANIFEST-v174.json、SHA256SUMS-v174 与逐文件 SHA256 在 ledger.json。没有自定义或改写 intrinsic 合同。规则工具整体复制到 tools-vendor/，当前实际版本为 rvv_ptr_lower 1.23.10，门禁只调用该副本。A/Bopt/harness 的 Git blob 与 pairing-raw.json 已独立核对一致。

主要复用 c19 已完成 E1 包的可搬移 runner、数组策略及可靠性证明、分块与尾部证明结构、逐义务编译、假设审计、合同门禁和 intrinsic 差分生成器；原版执行 harness 结构来自 c14。新写 unary sqrt 数学桥接、RVV 块语义、流水不变量、两侧注解生成器、组合规格和本题反例。W24 与旧 vsqrt 包用于复用评估、观察边界和历史经验参考，没有继承其旧 B0 或 E3 证明结论，也没有沿用旧 intrinsic 合同。

粗估复用省去约 50–70% 的证明基础设施搭建工作；这是工程判断，没有做受控成本实验，不能视为实测加速。

## 重试记录

1. 上一轮确认 v1.7.3 缺 RVV sqrt，按指令停止并提交请求。MSG-LIB174 后已解除该阻塞。
2. NEON 直接用真实头做 lowering 被 R31 拒绝；采用已批准 c19 的 parser-only 预处理路径后成功，没有人工 C 兼容补丁或工具修改。
3. 数学模型初稿有 bool/分离逻辑 scope 与 Flocq 隐式参数问题；对照定义修正，Model/Blocks/MemoryExtra/Witness/Counterexample 已新编译。
4. 初始 VC 通用脚本在 pre_process 已关闭目标后继续执行而失败，随后改用确定的脚本；其余义务按实际商余数、偏移等式、full→mixed、full→undef、尾部分支及数组拼接处理。没有战术级 timeout，没有新公理。
5. intrinsic 差分首轮对两版 QEMU 的 agnostic tail 作了全寄存器比较，失败；改为只比较相应 active prefix。第二轮发现旧生成器未登记本题 copy 来源，导致 coverage 断言失败；登记从本题生成头逐字提取的 copy 体与哈希后，第三轮 19 个模型检查文件、两个变异负控均通过，约 229 秒。没有改 intrinsic 语义。新 sqrt 的三种 VLEN 差分还由完整 v1.7.4 门禁重新执行。
6. 组合规格初稿遗漏策略使用的数组 extern 和 RVV 模型 import；补齐声明后 QCP/Coq 接受。
7. 开发义务的日志文件名在重试中复用，部分早期日志被覆盖；保留了各轮结果汇总，不能恢复完整逐命令成本。正式验收使用全新运行目录，不引用开发 .vo 或成功日志。

8. 首轮完整门禁 gate-run/ 的 198 条义务、组合规格及本题 intrinsic 差分已全部通过，但库基线验收发现包内遗漏 `gate/x86-tools/__pycache__/ops.cpython-310.pyc`，整体 rc=3、partial=true。已从只读原库按基线 SHA256 补齐，未改库内容。该历史 pyc 仅保留作基线身份核查，不是 Coq 证明缓存。
9. 加强了生成 copy 的 include/调用/无重定义检查；加载原语差分只保存 active prefix，VL=0 的空前缀不求值 intrinsic 返回值。原版/生成版加强门禁再次通过；数值合同和生产源码均未改动。
10. MSG-RESUME-NSV 会话恢复时，独立库验收与 active-prefix 差分未留下完成状态（前者 rc=null，后者无最终 status）；按中断记录保留，未计为成功。确认无遗留验证进程后，从空目录启动 gate-run2/ 完整重验。

11. gate-run2/ 再次闭合全部 198 条义务并通过加强后的本题差分，但库内 QCP 尚未执行时，64 GiB 申请被外层 32 GiB 硬上限拒绝（limit_exec.py 的 ValueError）。修正本包 runner 启动整库门禁时的外层上限为 64 GiB；库内 coqc 仍由原库限制在 32 GiB。未改库、源码或数学证明。先单独按同样外层上限复验库调用链，再从空目录做最终整包验收。

## 需要监督者与成本

当前没有新增 intrinsic、工具规则、源码修复或新公理申请。独立的 64 GiB 外层库门禁 runs/lib174-wrapped64/ 已完整 rc=0；最终整包与搬移验收均通过，暂无需要监督者解除的阻塞。

QCP 上限 64 GiB，coqc 上限 32 GiB，均有外层有限 timeout。开发配置 8 workers，完整门禁配置 32 workers。脚本资源统计不依赖 /usr/bin/time。正式 runner 的每条直接命令、退出码、耗时、资源上限记录在 status.json；嵌套差分子命令的完整 argv/退出码另存于其 status.json，部分只记录时间上限而无逐命令实际耗时；token 和会话累计处理时间当前不可可靠读取，标记未知，待监督者按 CLI 原始账本汇总。性能未测。

## 原路径最终完整验收

命令：`python3 pkg/proof/check.py --jobs 32 --run-dir gate-run3`，从空目录开始。rc=0，passed=true、partial=false、whole_kernel_verified=true，耗时 706.389 秒。NEON 51 条、三组 RVV 各 41 条、三组组合规格各 8 条，共 198 条义务全部通过 VC_Correct 与 Print Assumptions；策略可靠性证明的假设审计也在门禁内执行。

本题 intrinsic 差分 19 个模型检查文件与两个负对照通过；v1.7.4 库完整门禁（255 条命令）重新执行，全部通过。原版/生成版 16 组 C/QEMU 执行中复现原版 NaN 位差异，并验证工具生成 copy 的原体调用链。合同逐字匹配及 Require/Ensure 变异检查、B1 扫描、调用闭包、固定工具身份和编译参数检查均通过。详细命令和日志见 gate-run3/status.json。

## 搬移验收与交付复核

仅复制 pkg/ 到 relocated/pkg/（未复制 work/impl 或开发证明产物），执行 `python3 relocated/pkg/proof/check.py --jobs 32 --run-dir relocated-run`，从空目录开始，rc=0、passed=true、partial=false、whole_kernel_verified=true，耗时 761.482 秒。全部 198 条义务、本题 19 个模型检查与两个负控、完整库门禁均重新通过。

最终核对：原包与搬移包的全部 736 个钉住文件及 ledger 逐字一致；包内没有写死当前 work 路径；最终假设日志未出现禁止的 addr_of_arrow_field_inv。删除了开发阶段生成的一个未钉住 Python 字节码缓存，保留库基线所钉住的历史 cache。汇总见 DELIVERY-STATUS.json，正式运行日志保存在 gate-run3/ 与 relocated-run/。

两次正式 runner 的最大子进程 RSS 分别为 2109904 / 2110816 KiB；该读数不是瞬时聚合内存。全部已启动任务均已正常结束，未留后台任务。
