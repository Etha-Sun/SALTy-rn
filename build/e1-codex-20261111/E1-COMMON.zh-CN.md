# E1（Codex/sol worker）共同要求 —— 监督者 2026-11-11

## 目标
证明 E1 的一对 kernel 等价（或给出原版不等价的反例，再证明条件版或修复变体）：
- **A** = 原始 NEON：`keaganchern/SALTy-rn@be16280c7` 的 `kernels/source/<k>.c`。
- **Bopt** = 最终优化的 RVV：`keaganchern/optimized-rvv-kernels@80feb4564`。

两份都已经抽到你的 `work/impl/<k>.A-neon.c`、`work/impl/<k>.Bopt-rvv.c`。原来的差分 harness 在 `work/impl/<k>.harness.c`。**不要**读仓库工作树里的 `kernels/target/*.c`，那里有未提交的本地修改。RVV 固定 VLEN 128/256/512 三种都要证。

## 额度纪律（最重要）
Codex 周额度很紧，监督者会在剩余 60% 时停止新开 worker。请按下面的做法省 token：
1. **先复用，再动手。** 按下面"复用来源"的顺序找现成的东西，能抄就抄，能改就改，不要从零写。
2. **只读需要的部分。** goal 文件可能有几 MB，不许整读，用 `grep -n` 定位，再用 `sed -n 'a,bp'` 看局部。编译输出用 `| tail -40`。
3. **不要盲目试。** 证明失败时，先读报错、对照已经证过的同类证明，再改。同一个 VC 连续失败 3 次就换思路，或者记进 REPORT 跳过。
4. **长任务交给监督者。** 预计超过 2 小时的完整运行，写好命令放进 REPORT，由监督者在没有时限的环境里跑。
5. **卡住就早停。** 遇到需要裁定的问题（新条件、新公理、工具缺规则、intrinsic 库缺函数），写进 REPORT 的"需要监督者"一节就停下，不要绕。

## 复用来源（按优先级）
1. **统一 intrinsic 合同库（必须用）：** `build/e2e3-workers-20261106/intrinsics-v1/`（只读，校验和在 `SHA256SUMS`）。
   - NEON：`neon/neon_contracts.h` 和 `NeonLib.v`。
   - RVV：`rvv/rvv_contracts_vlen{128,256,512}.h`、`RvvArray.v` 等。
   - 约定见同目录的 `INTRINSICS-RULINGS.zh-CN.md`（第 1–20 条）和 `DESIGN-*.md`。
   - **不许在包里自己定义或改写任何 intrinsic 合同。** 库里缺的 intrinsic，写进 `work/REQUEST-INTRINSIC.md`（列出 intrinsic 名、用在哪里、你建议的语义），然后停下等监督者补库。包的 ledger 里要钉住库文件的 sha256。
2. **旧 40 个 kernel 的证明包：** `build/qcp-kernel-framework/verification/qcp/verified/<k>/`，对应旧 NEON 对 B0。里面的 spec、Coq 功能模型（例如 `GemmSpec/FmaModel.v`、`IntrinsicModel.v`、`IntegerFold.v`）、引理和反例分析都可以复用。复用价值的评估见 `research/project-plan-20261102/E1-PROOF-REUSE-MAP.zh-CN.md`。旧包里的 intrinsic 合同已经被统一库取代，**不要再用**。
3. **已批准的 E2/E3 包，作为结构模板**，其中 NEON↔RVV 的最接近 E1：
   - `w22-e3-f32qs8cvt/work/pkg-v3`（f32-qs8-vcvt NEON↔RVV，门禁最完整：合同逐字比较加变异检查、status.json、partial、difftest 重跑、反例在 C/QEMU 级复现）；
   - `w14-e3-f32rmax/work/pkg-v3`（f32-rmax NEON↔RVV）；
   - `w17-e3-rminmax-family/work/pkg-v3`；
   - `w04-e3-s8rmax/work/pkg-v3`。

   以上路径都相对于 `build/e2e3-workers-20261106/`。check.py 的门禁结构、B1 扫描、witness、call closure 都直接参照这些包。
4. **经验和坑：**
   - `build/e2e3-workers-20261106/COMMON-RULES.zh-CN.md`：门禁最低要求六条、B1、禁用公理；
   - `build/e2e3-workers-20261106/PROOF-GUIDE.zh-CN.md`；
   - `research/bugs/qcp/QCP-*.md`：已知的 QCP 缺陷及绕法，尤其是 QCP-B1、006、007、009、010、012、016；
   - 证明加速：W13 的 `fsep_apply`、`vc_auto_x`（`w13-e3-vtanh/work/proof/coq/Unit/vtanh_head.v`），W19 的 `remember` 抽象。

## 硬性规则
- 只在你自己的 `work/` 目录里写文件。不提交 git，不改仓库其他文件。
- 源码改写只能用规则工具 `tools/rvv_ptr_lower`（仓库当前版本 v1.15，放进包内时钉 sha256）。不许手改 C。QCP 崩溃需要人工补丁时，走"人工审核兼容改写"流程（补丁加等价说明），交监督者预审、用户签字，签字前不进包。
- 不许新增公理。Print Assumptions 的结果只能出现 `build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt` 里的公理。禁止使用 `addr_of_arrow_field_inv`。
- 输入与输出互不重叠（不覆盖原地调用）是用户已定的 **C-018**，直接使用，标 `[VEKTO-C-018]`，不用停下来问。
- 不许弱化 spec、不许缩小输入域来换取证明通过。遇到反例按 L1–L3 处理：
  1. 先查 XNNPACK 的调用路径和 init，能证明这个输入不可达，才能加条件（条件要写依据，标 `[VEKTO-C-候选]`）；
  2. 输入可达，就是 A 或 Bopt 的 bug：保留原版不等价作为主结果，再做修复变体（标 `[VEKTO-V-候选]`）。
  3. NaN 类差异按用户 P-NaN 的决定处理：算一类问题，有简单修复的就修复。
- 门禁最低要求六条都要满足：合同逐字相等加变异检查；difftest 在门禁里重跑；原版反例在 C/QEMU 级复现；status.json 记录完整命令行，部分运行不得 rc=0；只用钉住的工具；有 C 函数体的辅助函数，difftest 要执行原函数体。另外，`-ffp-contract=off` 等编译前提要写进 ledger，由门禁检查。
- 并行用 `--jobs 32`；每个 coqc 要有 timeout，内存不超过 32 GiB。

## 交付
`work/pkg/`，结构参照模板（impl/、spec.c、spec/、proof/、ledger.json、contracts 引用统一库）。从空目录运行 `python3 proof/check.py --jobs 32 --run-dir <空目录>`，rc=0，然后写 `work/REPORT.md`。REPORT 包括：
- 结论（等价、条件等价或反例）；
- 复用了什么、新写了什么，并大致估计复用节省了多少；
- 条件和变体；
- 需要监督者处理的事项；
- 重试记录。

第一阶段（复用评估和计划，**写完就停**）：读 A 和 Bopt、旧包、复用图和模板，写 `work/PLAN.md`。内容包括：A 和 Bopt 的差异、可能的反例、复用哪些文件、库里缺哪些 intrinsic、预计工作量。监督者审完再进入第二阶段。这一步是为了避免方向错了白烧额度。

## 关于平台的内容检查（监督者 11-11 补充）
Codex 平台可能把"越界读、保护页、崩溃"这类表述判定为安全风险，中断会话。所以内存访问范围的问题**一律只做代码分析**，再写成合同里的 Require，不做保护页或触发崩溃的实验。描述时用"可读范围"、"合同前提"、"差分测试"、"等价性反例"这类说法。

## 有 XNNPACK 依据的条件不用停（监督者 11-11 18:20 补充）
如果一个条件能直接引用 XNNPACK 代码（参数检查、init、assert、operator setup 里怎么设置 stride 等）证明它在真实调用路径上必然成立，就**直接采用**：标 `[VEKTO-C-候选]`，在 REPORT 的"条件"一节列出代码位置，**然后继续做**，监督者最后统一审。只有以下几种情况需要停下等裁定：找不到 XNNPACK 依据的条件、新公理、spec 收窄、工具缺规则、库缺 intrinsic。

## 工具生成的拷贝辅助 qcp_copy_*（监督者 11-11 18:42 补充）
统一库已经给它们提供了合同。QCP 单元里把它们当作**没有函数体的库合同**，不要展开宏体，也不要申请新规则。按门禁第 6 条，差分测试要执行工具生成的 copy 体，并在门禁里检查 harness 确实 include 了生成的头、调用了它、没有重定义它。

## QCP 策略规则不算"缺规则"（监督者 11-11 19:58 补充）
资源匹配或地址化简的问题，如果一条 QCP 策略（`.strategies`）就能解决，**直接在包内写策略并证明它可靠**（StrategyCheck 生成的 proof 文件要编译通过，并通过 Print Assumptions 白名单检查），不用停下。策略是证明工件，不扩大可信基。写策略时尽量用共享 `?p` 的模式，避免 infer() 配对匹配在原子多时爆炸。只有需要改 C 源码的才算"工具缺规则"。

## 证明脚本不得含战术级 timeout（监督者 11-12 补充）
c01 复检中一个义务在高负载下撞上 `first [solve [timeout 10 ...] | ...]` 而失败，单独重跑通过。证明能否通过不能取决于机器负载。生成的证明里不要用 Coq 的 `timeout N` 战术（包括放在 first/solve 里做分支选择）；按义务直接选定战术。每个 coqc 进程的外层墙钟和内存上限照常保留。

## 修复变体（A_fixed/Bopt_fixed）怎么生成（监督者 11-12 澄清）
"源码改写只能用规则工具、不许手改 C"指的是**保持语义的 lowering/QCP 兼容改写**。L2 判定后的**语义修复变体**不在此列，按已批准包（c05、c07）的做法：
1. 在 `pkg/variants/` 放修复补丁 `<side>_fixed-<名>.patch`（对冻结原版，fuzz=0）和补丁后的源文件，每处改动配等价/修复说明，标 `[VEKTO-V-候选]`；
2. 门禁校验：冻结原版哈希 + 补丁哈希 = 变体文件，变体除批准改动外与原版逐字相同；
3. 变体再经规则工具 lowering，之后流程与原版相同；差分测试变体 vs 另一侧（以及修复点的回归用例）；
4. 修复变体由监督者预审，作为变体登记（V-xxx）供用户审阅；不需要用户签字才能继续证明。用户签字只针对"QCP 崩溃的人工兼容改写"。
修复应是最小的、贴近 XNNPACK 参考语义的改动，不得顺手改其它行为。

## 不再因"工作量大"停下（监督者 11-12）
用户要求所有剩余 E1 题并行做到底。BRIEF 中"定理太大就估工作量后停下"的例外取消。只在以下情况结束一轮：需要用户签字的 QCP 人工兼容改写；库/工具缺项且其余部分确实无事可做；需监督者跑的单次超过 2 小时命令。

## 包必须可搬移（监督者 11-12）
监督者复检会**只**把 `pkg/` 复制到别的目录再跑（pkg 外的 work/impl 等不会被复制，冻结原版须放进 pkg/impl/）。存档文件（bridge.h、spec、ledger 等）里不要写死工作目录的绝对路径；生成物放 run 目录或比较前归一化路径。交付前自己复制到另一路径跑一次完整门禁。

## 修复变体必须先经监督者批准（监督者 11-12，用户要求，最高优先级）
用户不希望 kernel 被大幅修改。从现在起：
1. 任何 A_fixed/Bopt_fixed 补丁在**用于证明之前**必须写 `FIX-PROPOSAL.md` 交监督者批准：逐处列出改动、对应的 XNNPACK 参考语义依据（文件:行）、为什么这是 bug 而不是实现差异、逻辑改动点数和 C 行数。未批准的补丁不得继续证明。
2. 只修偏离 XNNPACK 参考语义的真实 bug。**浮点求和/FMA 顺序、NaN 传播与 NaN 位、XNNPACK 自身未规定的行为不修**，按 L2 给条件结果（如 C-017 无 NaN）或保留不等价结论。
3. 不得为了便于证明而改写代码：不得把向量代码改成标量、不得重排计算以照抄 A、不得删减优化。重复的同一改动用一个 static inline 辅助函数。
4. 已有补丁一律视为未批准，等监督者审计结果。

## A（NEON 参考）尽量不改（用户 11-12）
A 是参考语义。对 A 的任何 C 修改同样必须先交 FIX-PROPOSAL.md 经监督者批准；优先用输入域前提（如计数上界）代替修改 A。

## 代码与补丁中不得出现中文（用户 11-12）
所有准备提交的 C 源码、头文件、补丁（variants/*.patch、*_fixed*.c、lowering 产物中的注释）只用英文。标记写 `[VEKTO-V-candidate]`、`[VEKTO-C-xxx]`，不要写"候选"等中文。说明文档可以是中文，但 C 代码与注释必须是英文。

## 资源（用户 11-16）
单个 QCP 进程的内存上限统一为 64 GiB（不再用 16/32 GiB）；有限 timeout 照旧。runner 里写死 16/24/32 的，下次修改时加上 64。多个 kernel 可以并行。GPU 有人用时，vekto.slice 夜间（0–8 点）96 核、白天 64 核。
