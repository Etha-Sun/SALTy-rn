# c27 f32-vlrelu 报告（2026-11-30）

原版不等价是主结果：NaN 位反例已在冻结 C 原件/QEMU 上复现。原件未修改。采用已批准的 C-017b、C-018 后，NEON 与 RVV VLEN128/256/512 的 QCP 条件部分正确性完整门禁已经通过；搬移副本的完整复检也已返回 0，交付包为 pkg/。

## 对象与依据

A 来自 SALTy-rn@be16280c7，Bopt 来自 optimized-rvv-kernels@80feb4564，原件与原 harness 的 SHA256 均在 pkg/ledger.json。统一 intrinsic 库采用只读 v1.7.4，钉住 MANIFEST-v174.json、SHA256SUMS-v174 及使用的库树。规则工具整体 vendor 并钉哈希。只在本 work 与 /tmp 写入，不提交 git，不修改共享库或 kernel。

已完整读取 BRIEF、E1-COMMON 全部追加条目、E1-BATCH-NSV、MSG-LIB174、MSG-RESUME-NSV，以及项目交接要求的论文材料。旧 v1.7.3 缺库报告保存在 REPORT-initial-v173.md；两项缺项在 v1.7.4 已解决，REQUEST-INTRINSIC.md 标明历史状态。

## 原版反例与差分

最小复现：batch=4（一个 float），输入位 0xffc12345，slope=0.25（0x3e800000）。NEON 输出 0xffc12345；RVV VLEN128/256/512 都输出 0x7fc00000。完整门禁每次重跑冻结原件的 C/QEMU 反例。

每种 VLEN 的差分覆盖 20,500 次调用、10,516,500 个输出 lane，长度 1..1025，20 种 slope 位模式，覆盖带符号零、次正规数、无穷、NaN 和随机位模式。每种配置发现 1,131,080 个位差异，全部是双方均为 NaN；未观察到其他差异。有限测试不替代证明。

门禁另行执行原件与规则改写版，逐位一致，并检查生成 NEON copy 头确实被 include、改写函数实际调用 copy 宏、宏体为生成体且没有重定义；同时检查输出末尾哨兵。

L1 证据快照位于 pkg/evidence/，provenance.json 钉住 XNNPACK@867d5a344790802ee067be62f572c2e2722bf6fb 和文件 SHA256，快照已与对应 git blob 核对。microparams-init.c:664–672 直接复制 negative_slope，unary.c:394–404 检查参数对象存在，没有在这些路径逐元素排除 NaN。不宣称反例不可达；按本批已批准 NaN 类裁定保留原版反例、使用 C-017b，不修代码。

## 条件与证明范围

- C-018：输入、参数资源、输出互相分离；不覆盖原地调用。
- C-017b：slope、active 输入及其浮点乘积无 NaN。该条件也覆盖未被符号选择采用的乘积；没有排除次正规数、无穷和带符号零。
- NEON 的尾部额外三格可读，但无需初始化；以 mixed_full / some_pre 建模，没有为 padding 强加确定值。
- 计数是非零的 size_t 四字节倍数，未另加缩小计数范围的条件。
- RVV 为 SEW32、LMUL8，分别固定 VLEN128/256/512；不声称任意硬件 VLEN。浮点环境与观察范围见 pkg/README.zh-CN.md 和 ledger：AArch64 FPCR=0、RVV RNE/vstart=0，仅观察精确输出值，不包括 flags/traps。

spec.c 调用两个独立证明的完整函数体，后置条件要求双方输出为同一精确 binary32 列表。NEON 64 项、三个 RVV 各 84 项、三个组合规格各 5 项，共 331 项；全部组装为 Checked:VC_Correct，并对每个义务和策略运行 Print Assumptions 白名单审计。没有新增公理，没有使用被禁的 addr_of_arrow_field_inv，没有战术级 timeout。

结论受 QCP C 模型、统一 intrinsic 合同、规则 lowering 的源到模型边界约束，是条件部分正确性，不是编译器/硬件端到端正确性或终止性证明。七组前置条件内存见证沿用 W02 的显式 slope 地址 ps 抽象；它展示空间资源与数值条件同时可满足，不把不透明 QCP 字段地址评估器解释为具体 ABI 定理。

## 完整门禁与搬移

本地最终版本：runs/full-v174-04/status.json，--jobs 32，rc=0、partial=false、whole_kernel_verified=true，562.69 秒。空目录重新生成 lowering、QCP/Coq 工件、策略可靠性、合同逐字比较和变异拒绝、B1、全部函数体与组合证明、假设审计、native 差分、原版反例、七组内存见证。运行后再次核对全部钉住文件，哈希不变。

搬移副本：仅复制 pkg/ 到 /tmp/c27-f32-vlrelu-relocated-v174-04/pkg，以独立 replay/ 空目录重新运行相同完整门禁；完整返回 rc=0、partial=false、whole_kernel_verified=true，635.05 秒。全部 331 项和七组内存见证再次通过，native 差分和原版反例再次复现。状态、日志、最终模块与逐项证明源码归档于 runs/relocated-v174-04/；完整生成物仍在该 /tmp 路径。运行后两份包的全部钉住文件均重新核对一致，包内没有新增运行缓存。外部工具链用 --repo 指定，包内无本 work 绝对路径。

每个 QCP 上限 64 GiB、coqc 上限 32 GiB，有限进程 timeout；开发 --jobs 8，完整门禁 --jobs 32。status.json 保存完整命令、退出码、墙钟及 Python resource.getrusage 的累计子进程资源快照，不依赖 /usr/bin/time。Token、金额无法可靠观测，记为未知；未测 kernel 性能。

## 复用、新工作与重试

复用 v1.7.4 统一模型/合同，c14 数组策略和 NeonMemory，c28 乘法桥与交换律，W02 的具体内存见证方法。新增本 kernel 的 active 前缀/尾部数值引理、重叠末块 full→undef 资源证明、循环不变量、完整函数体证明和可搬移门禁。复用节省量未经受控测量，无法给可靠百分比。

历史失败和日志均保留：Zig 默认 cache 不可写；误用仅适于 HVX 的 --lp64-view；NEON 原生头解析 R31 拒绝；不变量缺少原始纯事实；通用 csimpl 战术耗时（已改为定向化简）；尾部资源拆分（已补可靠引理）。没有用改 kernel 或收窄条件解决这些问题。

full-v174-01/02 在准备阶段主动停止，退出 130，用于补强 copy 体执行检查。full-v174-03 完整通过，但第一次搬移检查发现 .lia.cache/.nia.cache 被误收进包，运行时更新导致哈希不符。旧缓存移到该历史运行目录保存，Coq 工作目录改为 run 目录，修正后的 full-v174-04 完整通过，包内钉住内容保持不变；不将旧缓存版本作为最终交付。

## 需要监督者

没有新 intrinsic、工具规则、公理、条件或源码修复请求。完整门禁与搬移复检均已完成，当前没有待处理的裁定或补库请求。
