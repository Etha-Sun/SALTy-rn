# c08 / E1 qs8-vadd-minmax

## 结论与当前状态

**主结果：冻结原始 A（NEON）与 Bopt（优化 RVV）不等价，反例由真实 XNNPACK init 产生；[VEKTO-V-候选] Bopt_fixed 在明确合同下与原始 A 等价，覆盖 VLEN 128/256/512。**

最终可搬移包的完整复检 `runs/package-relocated-v1/status.json` 已返回 **rc=0、partial=false、passed=true、equivalence_proved=true、finished=true**，796 项门禁全部通过，用时 1813.516 秒。当前包 ledger SHA256 为 `d5d3ff21e3aada2b3b9427e37ec7dad9c0b0d3f6283d16a6c2574be91b851ea8`，与最终状态及独立副本一致。最终证据索引见 `runs/FINAL-EVIDENCE.json`。

首轮完整门禁 `runs/package-complete-v3/status.json` 同样 rc=0（1888.350 秒）。随后只把 NEON 解析所需的 30 条普通原型从旧 W25 引用移入包内，去除该旧工作目录依赖，重新冻结清单。只复制 pkg 到 `/tmp/c08-qs8-vadd-relocated-20261112-v1/pkg` 后，从该路径 fresh 重跑完整门禁；未复制历史运行或 `.vo`。搬移命令和返回码见 `runs/relocation-status.json`。前后 7 个 C 注解单元及其 Coq 目标文件的 SHA256 均相同，包内没有原 c08 工作目录的绝对路径。

最终建立：NEON 389/389；RVV 每个 profile 60/60；比较器每个 profile 11/11，共 602 个实际 C VC、7 个完整 VC_Correct 组合。实际组合假设均为 STANDARD；35 个数学/见证定理 Print Assumptions 均 Closed，堆反射辅助 2 项单独审计。所有检查均由新生成物 fresh 编译，部分运行负例返回 3、未声明整核证明。

## 原版反例与 L1/L2 判定

batch=1，a=b=0，输入零点均 0；scale_a=scale_b=1/1024，scale_out=1，输出零点 4，输出范围 [-128,127]。链接固定 XNNPACK 的 `src/microparams-init.c` 原函数体，得到 am=bm=1048576、shift=30、bias=536870912。**A 输出 4，Bopt 输出 0。** Bopt 把输出零点乘 2^30 提前折入 32 位累加偏置；2^32 缩窄成 int32 后为 0（固定 Clang 目标的实现行为）。本反例的 int64 正数左移有定义，不依赖负数左移或非法 shift。

本地 XNNPACK HEAD 为 867d5a344790802ee067be62f572c2e2722bf6fb，相关文件由 ledger 钉住：

- `src/operators/binary-elementwise-nd.c:31-39,134-201`：qint8 add 选择 qs8-vadd 配置，检查 scale 正常、有限、正值，将参数交给 init；本例满足这些检查。
- `src/configs/binary-elementwise-config.c:1262-1266`：AArch64 绑定相同 scalar init。此处用于确认量化调用条件，不表示本任务 Bopt 已集成上游。
- `src/microparams-init.c:884-935`：产生上述乘数、shift、bias 和输出零点。差分驱动编译整个未改文件，以 gc-sections 保留链接所需代码。

因此该输入可达，不能添加“输出零点折入不回绕”条件排除它。保留原版差异为主结果，未缩小原版 spec 来获取等价结论。冻结来源由监督者提供：A=`keaganchern/SALTy-rn@be16280c7`，Bopt=`keaganchern/optimized-rvv-kernels@80feb4564`；本 worker 钉住副本哈希，未独立比对上游 git blob，未读取工作树 kernels/target。

## 修复变体与证明范围

`pkg/variants/Bopt_fixed-output-zero-point.patch` 仅取消输出零点提前进入累加偏置，并在 32→16 RNU 饱和窄化后执行 int16 饱和加输出零点；然后保留原 16→8 窄化与夹取。保留 VLA、LMUL、vmadd/vmacc 等优化结构。修复还移除了负输出零点左移。门禁对冻结 Bopt 使用 fuzz=0 应用补丁，结果与候选文件逐字节比较，再用固定规则工具 lowering。

MSG-03c 明确允许此生成流程，无需用户签字才能继续证明。变体仍标 [VEKTO-V-候选]，由监督者预审登记。每个 VLA 块多一条饱和加法，实际性能未测。

精确合同在 `pkg/spec.c` 和 `pkg/contracts/callees-vlen*.h`，包括：

- [VEKTO-C-018] 输入、输出与参数字段的内存资源分离；两输入各 batch+7 字节可读，两输出各 batch 字节可写。[VEKTO-C-候选] 按源代码分析确定 A 的 8 字节尾部读取范围；XNNPACK include/xnnpack.h:24-32 要求额外 16 字节填充，覆盖这里的 7 字节。没有异常内存实验。
- 0<batch<=ULLONG_MAX-7；azp/bzp/omin/omax 为 int8，ozp 为整个 int16 范围，bias 为 int32。[VEKTO-C-候选] 采用 init 代码给出的乘数绝对值不超过 2097152、shift 为 12..30（依据 src/microparams-init.c:884-935）。乘数界包含真实 init 的舍入边界值 2097152；未把 shift 粗界误认为精确可达像。
- VLEN 固定 128/256/512，SEW/LMUL 按实际 intrinsic；每个 profile 对任意符合 vsetvl 关系的确定性 vf 证明，不局限于 min(AVL,VLMAX)。little-endian，64 位指针，vstart=0，舍入模式显式 RNU/RDN。
- 观察输出字节完全相等，并保持合同中的输入和参数资源。QC/vxsat 等状态不在观察中。任意 batch 不意味着任意硬件 VLEN。

数学公共模型显式处理 int32 模运算、RNU、饱和窄化、int16 饱和加和夹取；RVV 证明覆盖活动 lane、任意合法 VL、前缀推进，NEON 证明覆盖 16/8 元素主循环及全部 1..7 元素尾部存储。比较器调用的签名、With/Require/Ensure 与实际证明单元逐字比较，仅归一化空白。

信任边界保留：批准 lowering 的源到模型联系、统一库 v1.6 intrinsic 合同及语义模型、QCP C 模型和 STANDARD 白名单公理、固定编译器/目标及 QEMU 原生证据。未新增 intrinsic 合同或公理，不使用 addr_of_arrow_field_inv，不声称编译器或 ISA 端到端正确性。纯数值定理 Closed 不能替代 C 函数体证明；这里另外检查实际 VC_Correct 组合。

## 完整门禁设计

从空目录运行 `python3 pkg/proof/check.py --jobs 32 --run-dir <空目录>`；可把 pkg 单独复制后在包中执行 `python3 proof/check.py ...`。包内冻结原件、补丁、工具 1.18、确定性 lowering、合同与证明，不依赖原工作目录的文件。共享固定 XNNPACK、Coq/QCP 工具链与 v1.6 库路径及 SHA256 见 ledger。

门禁要求全部通过才返回 0：包文件集合与哈希、外部钉住身份、库发布清单、B1 扫描；补丁精确生成；重新 lowering 并比对；实际调用闭包及统一库 provider；真实辅助函数体执行；标准和扩展原生矩阵；fresh 模型/桥接/非空性见证；重新生成并 fresh 编译 602 个实际 C VC 与 7 个完整 VC_Correct 组合；实际假设白名单；三 profile 合同逐字比较及各 12 个变异负例；部分运行返回非零负例；所有实际 intrinsic 的原生/模型差分及逐算子输出位变异负例；结束时身份保持。

最终门禁重跑原生回归：标准 80 配置×2565 组和扩展 44 配置×6156 组，覆盖 O0/O2、QEMU 7/11、三 VLEN 与全 1 尾部策略，执行原始/改写 A、原始/改写 Bopt、原始/改写 Bopt_fixed，执行工具生成 copy 原函数体，编译固定 `-ffp-contract=off -static`。扩展矩阵含 9 个正负输出零点、9 个 shift、4 个输入/乘数模式、19 个 batch 边界，专测修复与 A；其 counterexample_confirmed=false 是因为该矩阵不运行原 Bopt，原版反例由标准矩阵检查。

最终门禁内两侧实际 intrinsic 模型差分均通过：RVV 16 个算子×3 profile，249 个正向 Coq 文件和 48 个负例；NEON 30 个算子，217 个正向文件和 30 个负例。RVV 只比较有定义的活动 lane，copy/store/vsetvlmax 按全部已定义观察比较；vsetvl 校验合法关系、确定性并检查每种原生配置的 vf。NEON 存储校验写入字节和其余 sentinel 字节。两侧均在最终门禁中重新运行；单侧诊断必须返回 3，不能误记完整通过。

## 复用与成本

复用统一库全部 intrinsic 模型/合同及原生差分生成器；W22 的合同比较/变异门禁与包结构；W25 的普通 NEON 原型、字节视图/字符范围引理及堆资源重排结构。没有复用旧版 intrinsic 合同，也没有继承旧 A/B0 的等价结论。

新写本题数学公共 spec、修复桥接、两侧块/前缀/尾部引理，适配已检查堆反射/策略，生成本题 C 注解和实际 VC 证明，组装三 profile 比较器、真实 init 矩阵、实际调用 intrinsic 差分适配与完整门禁。粗略按层估计，复用省去了全部 intrinsic 语义层和大部分包/合同检查框架，约占若从零实现所需构件的 40%–60%；这是工程估计，无对照工时测量。精确模型 token/处理时间未知，各运行墙钟由 status.json 记录。

所有新 batch 配置 jobs=32，共用 32 个 Coq 槽；单 coqc 32 GiB 且有限外层时限，无 Coq 战术级 timeout。QCP 生成也有有限外层时限与内存上限。实际并发由依赖和独立义务决定。未提交 git，未写共享仓库文件，未启动子 agent。

## 重试记录与监督者事项

保留 history/ 旧报告及各 runs/ 的失败记录，未覆盖历史结果。主要修正：

- 早期原生编译缺 pthreadpool 头，采用已有普通声明 stub；测试构造 scale 比值 256 被真实 init 的严格上界拒绝，测试改为合法 shift=13；不改变主 shift=30 反例或证明范围。
- QEMU7 已知偶发 rc=-11，最多 3 次有限重试且逐次记录，QEMU11 交叉核对；不将失败尝试计为通过。
- 统一模型逻辑路径重叠改为独立目录；vext 同参数由批准工具生成 copy 解决，撤销早期 same 缺项请求。
- NEON 尾部注解及资源匹配经过多轮诊断，修正 QCP 活跃标量资源、字符范围推导、0 长度数组和地址归一化；两条最终残留义务分别修正所有分支反身性和可选等式重写后组合通过。没有通过丢弃输入堆或更改 C token 解决证明。
- intrinsic 差分适配修正 release 生成器的旧 inventory 路径、RVV 不确定尾 lane 观察范围和 NEON 各存储函数不同 sentinel；未修改 release 语义。此前失败/单侧运行状态保留。
- 完整包 v1 在工具身份检查拒绝共享 lowering 的变化（1.18→1.19）；从其他已冻结包取回相同 SHA256 的 1.18 放入本包。v2 发现其本地 stub-include 也须随工具复制；补齐同一普通头后重跑 v3，完整通过。随后冻结普通 NEON 原型，单独搬移 pkg 重跑。

需要监督者：预审并登记 [VEKTO-V-候选]，统一复核已列明 XNNPACK 依据的参数界和填充条件；论文结果按“原版可达反例 + 修复版合同下等价”呈现。不存在等待签字的人工 QCP 兼容 C 改写、库工具缺项或新增公理。完整门禁及最终可搬移包复检均已 rc=0；本轮全部命令结束。变体性能未测，仍保留候选标签。

## 最终结果文件

- `pkg/`：55 个冻结内容文件及 ledger；统一库 v1.6，包内工具 1.18.0。
- `runs/package-relocated-v1/status.json`：最终完整门禁，602 个 C VC，所有门禁通过。
- `runs/relocation-status.json`：仅复制 pkg 后从独立路径执行的完整命令，rc=0，canonical_unchanged=true。
- `runs/FINAL-EVIDENCE.json`：证明、假设、回归规模、负例、身份和搬移一致性的汇总。

最终原生矩阵共 476064 个 case-config 比较（80×2565 + 44×6156），两组均无失败尝试；原版主反例确认，修复版回归一致。intrinsic 模型差分共 466 个正向文件和 78 个输出变异负例，另有 36 个合同变异负例；所有负例均按预期拒绝，不把它们的非零返回码当作检查失败。
