# c23 f32-vdiv：新服务器重做

## 当前结论

原版 A/Bopt **逐位不等价**，差异为 NEON NaN payload 传播与 RVV canonical NaN。A 为 SALTy-rn@be16280c7、Bopt 为 optimized-rvv-kernels@80feb4564，源码 blob 已与配对审计核对。没有修改两侧源码，没有修复变体。

最小执行反例：batch=4，有效输入 A[0]=0x7fc01234、B[0]=0x3f800000。NEON 输出 0x7fc01234；RVV 输出 0x7fc00000。两版 QEMU、VLEN128/256/512 均复现。输入输出采用分离数组，NEON 尾部可读 cell 已提供。这是逐位观察下的反例，不是旧包“数值相等或双方 NaN”观察关系的反例，也不登记为新 XNNPACK bug。

条件目标为 C-017b/C-018 与下述内存规格范围内的整核 C 层部分正确性及共同输出规格。**完整门禁及仅复制 pkg 的搬移复检均通过（rc=0，partial=false），每次新生成并闭合 336 个义务。已交付 pkg/。**

## 可达性、条件及观察边界

- 冻结原 harness 的“除数避开零”是有限测试的生成策略，不能据此排除真实数据的 NaN。XNNPACK `benchmark/XNNPACK/src/operators/binary-elementwise-nd.c:73` 将 fp32 divide 映射到 vdiv config；`:500` 的 setup 接收输入指针，`:519` 起把它们存入上下文，不扫描元素或拒绝 NaN。因此不把该反例称为已证明不可达。
- [VEKTO-C-017b] `div_ok` 要求有效元素的两个输入及 QCP `fp32_div` 的结果非 NaN。这采用本批第 6 节及 CONDITIONS.zh-CN.md:90 的既有 NaN 裁定（XNNPACK PR #11652），不是由该 setup 代码推出的无 NaN 保证。只约束有效输出的运算，padding 不受无 NaN 条件限制；没有声明无关的尾部 lane 也不产生 NaN。
- 保留 Inf、非零数/零、有限数溢出到 Inf、±0、次正规数；不新增有限输入或除数非零条件。0/0、Inf/Inf 等产生 NaN 的有效运算被上述既有 NaN 条件排除。
- [VEKTO-C-018] 输入与输出不重叠。共同分离逻辑规格沿用旧 f32-vdiv 的四缓冲区两两分离形态，两个只读输入相互别名的情况也未覆盖；这项实际范围明确列出，不把 C-018 解释成对全部只读别名情形的证明。
- 每个输入用 `FloatArray.full` 提供 n+3 个已定义可读 float cell，输出各 n 个 cell；没有扩展到未定义 padding。尾部范围仅做静态代码分析。
- 两侧后置条件给出相同 `div_values` 列表，强于比较器的数值或双 NaN 观察；在本条件域内保持输出位值（含 ±0）。不声称原版在全部输入上逐位等价。
- LP64、小端、binary32 RNE，NEON FPCR=0（FZ=DN=AH=0），RVV frm=RNE，SEW32/LMUL4；固定 VLEN128/256/512，不声称任意 VLEN。
- `-ffp-contract=off`、`-fno-fast-math` 与 kernel 差分的 `-O2` 固定于 ledger，门禁检查实际命令。fflags/FPSR、终止性与真实 ISA/编译器精化不在形式化结论内。

## 复用和新增

指定 v1.7.3 确实缺少 m4 除法；初轮停在明确缺库条件，记录保留于 REPORT-initial-lib173.md、REQUEST-INTRINSIC.md 和 intrinsic-audit.json。收到 MSG-LIB174.md 后完整重读共同要求及本批补充，改用只读 v1.7.4。原样库副本及 MANIFEST-v174.json、SHA256SUMS-v174 的哈希进入 ledger；本次已比较副本的 617 个文件与发布源，逐字一致，未改写任何 intrinsic 合同。

大量复用同批 c19/c14 的门禁、比较器、数组策略、内存引理和 NEON 尾部证明；旧 f32-vdiv 包仅取数学/规格参考，不继承旧 B0 的成功结论，也不使用旧 intrinsic 合同。预计省去约 50–70% 的基础设施工作；没有受控成本实验，这个比例只是工程估计。

新写/适配除法 lane 桥接（确定性 FDIV，不使用加法交换律）、块/数组拼接、m4 固定 VLMAX 流水循环与尾循环不变量、非 NaN 见证、原版 NaN lane 反例、完整三 VLEN 的逐义务证明与可搬移门禁。规则工具使用当前仓库版本的完整包内副本，门禁仅调用这份工具。所有生产 C 改写来自规则工具，证明生成脚本只插入注释并核对 C token 相等。

新增包内策略 12 在精确匹配和分割规则之后，把尚不能匹配的 undefined 数组地址/长度等式变成 Coq 义务；不提前消耗较长数组。可靠性证明经 StrategyCheck、coqc 和 Print Assumptions 白名单检查，不扩大可信基。

## 开发证据

- `difftest-vdiv-originals/status.json`：原版两版 QEMU、三个 VLEN 的差分，复现 NaN 位反例；非双方 NaN 的结果差异为零。
- `generate-dev4/difftest/status.json`：两侧原版及生成版共 16 组运行，每组 97,152 个 lane；生成版与同 ISA 原版逐位相同，包括 NaN。完整门禁已另行重新运行，不复用此历史结果作判定。
- `models-dev/`：除法模型桥接、块模型和非空见证重新编译；见证采用 0/1，未错误沿用加法的 0/0。
- `intrinsic-dev/status.json`：所用 intrinsic 的 22 个模型检查文件通过，两个逐位翻转负对照被拒绝，22 个假设报告通过白名单。
- `neon-auto/` 与 `neon-manual1/`：60 个 NEON 义务分别 35+25 个通过。
- `rvv-auto1/`、`rvv-manual1/`、`rvv-manual2/`：VLEN128 的 71 个义务分别 49+14+8 个通过。
- `rvv256-dev/`、`rvv512-dev/`：各 71 个义务通过。
- `spec128-dev/`、`spec256-dev/`、`spec512-dev/`：各 21 个比较器和组合调用义务通过。
- `generate-dev4/`：所有三 VLEN 整核与 spec VC 生成完成，策略假设审计通过。仅为生成阶段，rc=3、partial=true。

## 重试记录

1. 初始复用复制遇到只读目录，复制未完成；该次误启动的 `difftest-originals/` 运行了旧 vadd 模板，**不计入本核证据**。随后仅调整本 work 内副本权限，重新复制 v1.7.4、当前规则工具和冻结 vdiv 原版，另用独立目录运行 vdiv。
2. parser-only NEON prelude 初版还声明了 vadd，导致 vdiv 解析失败；将该无函数体、无 intrinsic 合同的解析声明改为正确 vdiv 签名后成功。未修改生产 A，也未申请人工兼容改写。
3. RVV 流水收尾到尾循环的数组资源匹配失败。将策略改为直接产生等式的初版抢先消耗较长数组，造成 store 前提失败；恢复原精确/分割规则，把新策略降为后续 fallback 后，QCP 完整符号执行成功。三次诊断记录保留在 generate-dev2、generate-dev3、probe4。
4. NEON 与 RVV 通用脚本的未闭合义务改为逐义务证明；FDIV 不使用可交换关系。RVV 额外处理地址差的整除/余数、整寄存器覆盖前的 full→undef 转换。
5. RVV 部分 auxiliary 义务首次手写在 `entailer!` 后留下整结构体→数组资源目标；`debug9.v/.log` 只作 `Abort` 诊断，不计证明。随后在剩余空间目标中显式展开结构体谓词，8 个剩余义务通过。占位 list 参数无法推断的 copy 义务改为给出具体旧寄存器列表。没有战术级 timeout，没有通过新公理或缩域绕过失败。
6. 所有开发运行均保留独立目录；最终检查将使用新的空目录，避免覆盖上述证据。

## 需要监督者、性能和成本

当前无新增 intrinsic、工具规则、修复变体或新公理请求。原版差异及条件结果均已完成验收，请按既有 NaN 裁定登记；无待裁定的新条件或变体。

本轮未测性能。A/Bopt 保持原样；不声称新的性能收益或已测得的性能无影响。

命令、退出码、有限 timeout/内存和耗时见各 status.json。QCP 每进程 64 GiB，coqc 每进程 32 GiB，开发配置 8，最终配置 32。资源记录采用 Python resource，不依赖 /usr/bin/time。当前平台未提供可可靠读取的本会话 token 总数，记未知，待监督者用 CLI 成本台账补录；不记为零。开发证明 driver 只报告逐进程命令和墙钟，最终 runner 另记录子进程最大 RSS；它不是瞬时聚合内存。

## MSG-RESUME-NSV 恢复记录

已完整读取恢复通知、E1-COMMON、PLAN、REPORT 及本批补充。恢复通知更新额度口径为剩余 ≥30% 可继续，继续使用 v1.7.4。开发阶段实际已完成：VLEN256、VLEN512 各 71 个 RVV 义务通过，spec256/spec512 各 21 个义务通过（各自 *-dev/status.json）。

恢复时原完整门禁的工具会话 ID 已不可用；final-run/status.json 仍为 rc=3、partial=true，最近落盘的完整闭合记录为 NEON、RVV128、spec128。保留整个 final-run，不能把已有 .vo 或尚未落盘的后续步骤计为完整成功。重新使用空目录 final-run-resumed 做完整门禁；这是会话中断后的重跑，不是为修补失败而重复运行。包文件和原版源码保持冻结不变。

## 完整门禁（已通过）

命令：`python3 pkg/proof/check.py --jobs 32 --run-dir final-run-resumed`。

新空目录完整验收 rc=0、passed=true、partial=false、whole_kernel_verified=true；耗时 829.914 秒。新生成并闭合 NEON 60、RVV 3×71、比较器/组合调用 3×21，共 336 个义务；每组通过 VC_Correct 与 Print Assumptions 白名单检查。策略可靠性证明也在本次门禁重新生成、编译并审计。

合同逐字及 Require/Ensure 变异检查通过；原版及生成版两版 QEMU、三 VLEN 的 16 组差分各 97,152 个 lane，复现原版 NaN 位差异，生成版与同 ISA 原版逐位相同。intrinsic 差分的 22 个 Coq 模型文件、22 个假设报告通过，两个逐位翻转负对照被拒绝。合法条件域的 C 执行见证为本次差分 k=1 的 0/1 输入，数学见证为 Witness.spec_witness。

根 status.json 记录 420 条命令（子脚本的完整子命令另存其 status.json）。最大子进程 RSS 为 2017064 KiB，约 1.92 GiB；不是瞬时聚合峰值。

已仅复制 pkg 到 relocated/pkg，并逐文件验证 845 个钉住文件及 ledger 相同；搬移完整门禁运行目录为 relocated-run，已通过（详情如下）。

## 搬移复检及最终交付（已通过）

仅复制冻结 pkg 到 relocated/pkg，执行 `python3 relocated/pkg/proof/check.py --jobs 32 --run-dir relocated-run --repo-root ../../../..`。从空目录完整重建，rc=0、passed=true、partial=false、whole_kernel_verified=true，耗时 843.632 秒，同样闭合 336 个义务、22 个模型检查及两个负对照。

最终核对原包与搬移包的全部 845 个钉住文件及 ledger 逐字一致，外部工具哈希未变；冻结原版与 work/impl 对应文件仍一致。汇总与 status 哈希见 DELIVERY-STATUS.json。两次完整运行的所有子进程已经结束，没有留后台任务。本轮未提交 git。

中断前 final-run 的状态仅保存到最后完整 checkpoint；未落盘步骤的完整命令耗时无法恢复，成本记录不完整，不能据此精确汇总整个会话成本。成功运行的精确命令、耗时与资源记录分别保存在 final-run-resumed 和 relocated-run 中。
