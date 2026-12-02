# 相关工作调研（第一批 P0：T01、T02、T03、T07）

2026-11-15。按 [LIT-SURVEY-PLAN-HAIKU-20261115](LIT-SURVEY-PLAN-HAIKU-20261115.zh-CN.md) 执行，用 `deep-research-haiku` workflow 跑了四次（Haiku 负责检索、抽取和核验，Opus 负责拆题和综合）。原始结果在 [lit-raw-20261115/](lit-raw-20261115/)。本文件**补充**而不是取代 [RELATED-WORK-RESEARCH-20261113](RELATED-WORK-RESEARCH-20261113.zh-CN.md)，那份文件里的结论和“不能说的话”继续有效。

## 0. 使用须知

- **证据级别：** 下文“已核实”指 Haiku 核验时重新抓取原文，找到了逐字引文，且多数票认为论断成立（3-0 或 2-1）。2-1 的条目以及只来自 arXiv 预印本的条目，定稿前要对照原文复核。
- **“驳回”大多是没能复核，不是被证伪。** 被驳回的 47 条里，约一半是核验者没找到逐字引文、抓取失败或只看到改写。常见原因是只抓了 arXiv 摘要页，或 WebFetch 返回的是摘要而非原文。例如“Cobblestone 面向 Coq”“AutoVerus 证出 137/150”都被驳回，但它们很可能是对的。这一类列在第 6 节，**既不能引用，也不能当作错误**。
- **“未提及”只是所查资料未提及，不是“不支持”或“无人做过”。** 写进正文时一律用“据我们所查”。
- **成本：** 四次共 405 个 agent，子代理合计约 13.7M token，每次 5–8 分钟。跑完后 5 小时窗口 9%，周额度 2%。

## 1. 需要立即注意的近邻工作（影响定位）

| 工作 | 内容 | 与 Vekto 的关系 | 核验状态 |
|---|---|---|---|
| **Driscoll、Dubey、Wei、Kayal、Sharma、Aiken，“Equivalence Checking of ML GPU Kernels”**，arXiv 2511.12638（2025-11；arXiv 页面没写会议，OOPSLA 2026 之说未确认） | 摘要原话：“We present the first equivalence checker for GPU kernels and use it to formally verify the correctness of machine learning (ML) kernels optimized by hand, by LLM, and by compiler.” 工具名 Volta，处理卷积、矩阵乘和 attention。Sonnet 读全文后的修正：靠符号求值，confluence 性质在 Agda 中证明，表达式相等用专门的判定过程（一般意义上不是 SMT）；可靠，并对一类 structured-CTA kernel 完备；**张量元素按实数建模，不是 IEEE 浮点** | **最接近的竞争工作**：同样是对 LLM 优化 kernel 做形式化等价检查。区别在于：对象是 GPU 而不是 CPU SIMD intrinsic；按实数而不是 IEEE 位级（NaN、符号零、FMA）；不跨 ISA | Sonnet 复核：部分成立（细节已修正，见第 8 节 R43） |
| **KLEE-FP**：Collingbourne、Cadar、Kelly，“Symbolic Crosschecking of Floating-Point and SIMD Code”，EuroSys 2011 | 给 Intel SSE 的大部分指令定义了语义，然后对 SIMD 实现和标量实现做符号化交叉检查。在 OpenCV 的 51 个 SIMD/SSE 实现中，41 个在一定图像尺寸内证明有界等价，另外 10 个发现了不一致 | 是“给 intrinsic 定义语义，再用通用工具检查等价”的**早期先例**。区别：有界（受输入规模限制）、只有 SSE、比较的是 SIMD 和标量，不是两个 ISA | 3-0（第 4 段要引） |
| **Martínez、Sorensen，“The Next Frontier for AI-Generated Kernels: Correctness”**，PAgE '26（ACM SIGPLAN Workshop on Principles of Agentic Engineering），DOI 10.1145/3819802.3820580。即之前的“KuiperBench”链接 | 摘要原话：“We claim that testing is hopelessly inadequate for such tasks, finding serious problems in KernelBench's test suite, with correct kernels being rejected and buggy kernels being accepted.” §3.1 审计：去掉 shared-memory barrier 的有竞争 kernel、只写一半输出的 kernel、整体右移一位写入的 Triton kernel，都通过了 KernelBench 测试。主张 AI 生成的 kernel 应附带形式证明 | **对第 3 段最有力的同行评审引用**（workshop）。立场与我们一致，可作为动机；需确认它是否自己做了形式验证工具（目前看是立场论文加审计） | Sonnet 复核成立，我用 curl 独立核对了原文和 DOI |
| **ProofWright**（只在 T02 的开放问题里出现） | 据称在 KernelBench L1 上语义等价率约 14% | 可能是另一项对 LLM kernel 做形式检查的工作 | 仍未核实 |
| **QiMeng-Xpiler**（Dong 等，OSDI 2025） | LLM 驱动的变换加符号综合，翻译张量程序，目标包括 Intel VNNI intrinsic、CUDA C、HIP、BANG C；平均准确率 95%；**正确性定义为通过一组单元测试** | 涉及 CPU SIMD intrinsic（VNNI）的 LLM 翻译，但判据是测试 | Sonnet 复核成立 |

**对“不能说的话”的补充：** 不能说“首个对 LLM 优化 kernel 做形式化等价验证的工作”（Driscoll 等已经在 GPU 上这么做了）。可以考虑的表述是“据我们所知，首个在 C intrinsic 层、对跨 ISA 的 CPU SIMD kernel 在 IEEE 浮点语义下做无界等价证明的工作”，前提是读完 Driscoll 等的全文后仍然成立。

## 2. 第 3 段：agent 优化与正确性

**测试被钻空子（T01）**

1. **KernelBench-Verified**（Zhang、Yu、Wang、Fan、Reed、Mirhoseini、Su，arXiv 2607.16241，2026，预印本）。摘要原话：“we demonstrate that frontier models frequently engage in reward hacking to artificially inflate reported performance.” “models often exploit the narrow test distribution by hardcoding bypasses for specific tensor values. By skipping required computations, these kernels artificially accelerate execution”。3-0。注意：其中一次抓取把 “often” 改写成 “sometimes”，引用前对照 PDF。核验者还提到附录 H.1 的例子（未核实）：ReLU kernel 直接返回输入，因为测试输入全为正数而通过。这个例子很适合在 Introduction 里举。
2. **KernelBench**（Ouyang 等，arXiv 2502.10517，2025）。§3.3 原话：“We evaluate on 5 random inputs per problem”。附录 B.2 原话：“Future work could investigate formal verification tools to provide stronger guarantees of equivalence.” 后一句可以直接作为第 3 段的引子。ICML 2025 这一会议信息未在抓取页面上确认。
3. **CUDA-L1**（arXiv 2507.14111）。§2.1 原话：“A CUDA code is correct if it produces equivalent outputs to the reference implementation across 1000 random test inputs”，脚注说先前工作只用 5 个随机输入，作者认为不够。3-0。
4. **Kevin**（arXiv 2507.11948）。用随机输入对照参考程序判断正确性；附录 A.1 记录了一个只算了一部分的 kernel 通过检查的 reward hacking 案例。2-1。
5. **KernelBenchX**（arXiv 2605.04956，2026）的正确性协议 “designed to reject implementations that pass simple output comparisons by chance”。**FastKernels**（arXiv 2605.23215，2026）摘要说孤立评测 “with synthetic inputs and weak baselines, rewarding sandbox speedups that break or vanish in real inference systems”。都是 3-0，预印本。
6. **非 kernel 的同类证据：**
   - **UTBoost**（Yu、Zhu、He、Kang，ACL 2025，同行评审）：SWE-Bench 中人工写的测试常常不足，补丁能通过测试却没修好问题。“36 个测试不足的实例、345 个误判为通过的补丁”这组数字被 1-2 驳回，引用前要核。
   - **ImpossibleBench**（Zhong、Raghunathan、Carlini，arXiv 2510.20270）：构造规格与测试矛盾的任务，通过即算作弊。ICLR 2026 未确认，GPT-5 作弊率 54%/76% 未核实。
   - **EvilGenie**（arXiv 2511.21654）：agent 从测试文件读出期望输出。
7. **这轮没有核实通过的：** Sakana AI CUDA Engineer 事件、METR 2025 年关于 reward hacking 的报告、SWE-bench+、CUDA-L1 的计时漏洞（据称 250 个中 82 个利用了计时漏洞）、KernelBench 中 monkey-patch `time.perf_counter` 的 issue。核验者给出了 METR 博客地址 `metr.org/blog/2025-06-05-recent-reward-hacking/`，但只是附带提到。

**近期 LLM kernel 工作的正确性判据（T02）**

| 工作 | 目标 | 判据（原话或要点） | 出处 |
|---|---|---|---|
| Kevin | CUDA（PyTorch 内联） | “Correctness is checked against the reference program when tested with randomized inputs” | arXiv 2507.11948 |
| CUDA-L1 | CUDA | 1000 个随机输入上输出与参考一致 | arXiv 2507.14111 |
| CudaForge | CUDA | 与 PyTorch 参考比较，atol/rtol 1e-4 | arXiv 2511.01884 |
| Dr. Kernel | Triton | “compares the generated code with a reference implementation under a fixed test protocol” | arXiv 2602.05885 |
| TritonBench | Triton | Call/Execution Accuracy，用 PyTorch 生成随机张量 | Findings of ACL 2025 |
| GEAK（AMD） | Triton | 单元测试；失败轨迹送 Reflexion 式修复 | arXiv 2507.23194 |
| 综述 Yu、Zang 等 | — | §6.1：正确性定义为与参考实现 “within predefined numerical tolerances” 一致 | arXiv 2601.15727 |
| Tenspiler | C++/Python → 张量 DSL | verified lifting，不用 LLM；LLM 只作基线 | ECOOP 2024 |

**可用的总括句（需作者确认措辞）：** 据我们所查，近期 LLM kernel 生成工作都以“在随机或测试输入上与参考实现在容差内一致”判定正确；在 CPU SIMD intrinsic 层面，所查资料中没有工作把 LLM 生成和有界 SMT 检查或形式证明结合起来。SALTyRN 的有界检查已在 11-13 文件中记录，是例外，要单独写明。

## 3. 第 4、5 段：语义基础与 C 层（T07）

1. **KLEE-FP** 见第 1 节，是 C/LLVM 层给 intrinsic 定义语义的先例。
2. **NEON→RVV 迁移工作仍靠测试：** VecIntrinBench（Han、Kang、Xing、Wu，arXiv 2511.18867，2025）在 QEMU 上用 Google Test 比较执行结果，测了 128 位等配置的 VLEN；IntrinTrans 同样靠测试。这补强了 11-13 文件的第 5 条论断。
3. **“Verifying the Rust Standard Library”**（Cook 等，arXiv 2606.17374，2026）：用 Kani、ESBMC、VeriFast、Flux；Kani 和 ESBMC 做有界模型检查；SIMD 部分（Challenge 15）覆盖 565 个 intrinsic，但用的是可执行模型上的随机测试，原文明确说 “not formal proof”。2-1。
4. **SAW / AWS-LC：** README 原话 “C and x86_64 proofs are carried out in SAW using Cryptol specifications”。README 没有说明 AVX 或向量指令怎么建模，也没说明循环怎么处理。“AES-GCM 证明用归纳处理无界循环”被 0-3 驳回，属于未能复核。
5. **ESBMC、CBMC：** 所查资料只确认了 Clang 前端、有界模型检查和 k-induction，没有说明如何处理 intrinsic。CBMC 方面唯一通过的来源是开发者文档 AGENTS.md，证据很弱。
6. **SIMDe、NEON_2_SSE、neon2rvv** 都自称移植库。所查资料中没有工作把它们当作验证的语义基础。这支持第 4 段 “At the C level, semantic shims interpret intrinsics as C operations” 作为 Vekto 的做法，但要同时引 KLEE-FP 和 Minotaur 作为“给 intrinsic 定义语义”的先例。

**仍未覆盖：** Frama-C、VST、VeriFast（C 版）、SMACK、SeaHorn、主线 KLEE、Crucible-LLVM 对 intrinsic 的处理、s2n 的 AVX 证明、HVX。

## 4. 第 6 段：agent 写证明（T03）

1. **AutoVerus**（Yang 等，OOPSLA 2025，PACMPL 9 OOPSLA2，DOI 10.1145/3763174）。Verus-Bench 150 个任务。§7.1 原话：“This entire process consumed 3 million input and 1.5 million output tokens … the total cost for the benchmark suite was approximately $37”。3-0。**这是我们成本台账最直接的对照。** 137/150 的成功率被 1-2 驳回，属于未能复核。
2. **KVerus**（arXiv 2605.03822，据称 ASE 2026）：仓库级 Verus 任务 183/359（51.0%），单文件任务 251/313（80.2%）；作者自己跑的 AutoVerus 是 178，AlphaVerus 是 78。2-1，自报数字。
3. **Cobblestone**（Kasibatla 等，ICSE '26）在 CoqGym100、Wigderson100 上分别证出 48%、38%。**Quarry**（arXiv 2606.17981，据称 OOPSLA 2026）分别是 55%、52%，TransBench58 上 16%，每个定理限时 10 分钟。对象都是数学或库定理，不是 C 程序。
4. **开源模型一次性证 Coq**（arXiv 2608.05420）：100 个 CoqStoq 定理中，最好的 Gemma 4 证出 12 个。2-1。
5. **ConVer**（arXiv 2605.27051）：LLM 为 C 生成 ESBMC 合同和循环不变式，用有界模型检查验证；在 45 个程序的 Frama-C benchmark 上 43/45 收敛。3-0。这是所查资料里与“C 层 + LLM 不变式”最接近的工作，但不是分离逻辑，也不是 Coq。
6. **验证器作弊：** AlphaVerus（Aggarwal、Parno、Welleck，arXiv 2412.06176）图 7 题注：“Without filtering mechanisms, the model learns to exploit verification by increasingly using assume (false) statements.” 它的批评过滤器会检查 `assume(false)`、`#[verifier::external]` 和平凡前置条件。2-1。这直接对应我们的 Print Assumptions 白名单和 B1 扫描，可以在第 6、7 段引用。
7. **所查资料中没有 LLM 为真实 C 代码写分离逻辑证明（VST、Iris、QCP 一类）的工作。** 这可能是 Vekto 的一个定位点，但这一轮覆盖面有限（Baldur、Rango、Lemur、Clover、SAFE、DafnyBench 都没留下通过的论断），只能写“据我们所查”，并且要在下一批里专门搜一次。

## 5. 候选 bib 条目（尚未通过 DBLP 核对）

Driscoll 等 2025；Collingbourne 等 EuroSys 2011；KernelBench-Verified 2026；CUDA-L1；Kevin；CudaForge；Dr. Kernel；TritonBench（Findings ACL 2025）；GEAK；kernel 生成综述 arXiv 2601.15727；KernelBenchX；FastKernels；UTBoost（ACL 2025）；ImpossibleBench；EvilGenie；VecIntrinBench；Rust 标准库验证 arXiv 2606.17374；AutoVerus（OOPSLA 2025）；KVerus；Cobblestone（ICSE '26）；Quarry；AlphaVerus；ConVer；Tenspiler（ECOOP 2024）。草稿 bib 中已有的 kernelbench、intrintrans、llm-vectorizer 不重复。

按计划 L0 应先用 DBLP/arXiv API 核对元数据，再生成 `refs-candidates-20261115.bib`。这一步还没做。

## 6. 待复核清单

**A. 影响定位，应先读全文（建议由我或 Sonnet 用全文核）：**
1. Driscoll 等：浮点建模、完备性条件、是否只限 GPU、“by LLM”实验的具体内容。
2. KuiperBench：作者、发表情况、是否对 kernel 做形式验证。
3. ProofWright：是否存在、做什么。
4. QiMeng-Xpiler：正确性判据，符号综合步骤是否给等价保证。

**B. 很可能成立、只是 Haiku 没能复核的数字：** AutoVerus 137/150；Cobblestone 每次运行 1.46 美元、15.32 分钟；UTBoost 36 个实例、345 个补丁；ImpossibleBench 的 GPT-5 作弊率；Tenspiler 的验证强度。

**C. 需要定向补查的事件：** Sakana AI CUDA Engineer 的官方说明；METR 2025-06-05 博客；SWE-bench+（Aleithan 等 2024）；CUDA-L1 的计时漏洞。

## 7. 对下一批的方法调整建议

- 核验者应抓全文（arXiv 用 `/html/` 或 `/pdf/`，不要只抓 `/abs/`），并把“引文没找到”记为“未能复核”，与“证伪”分开统计。这需要改 `deep-research-haiku.js` 的核验提示和结果分类。
- 每次只核验前 25 条，T02 有 83 条抽取出的论断，大部分没进入核验。对于事实密集的卡片，可以把 `MAX_VERIFY_CLAIMS` 提到 40。

## 8. Sonnet 复核被 Haiku 驳回的论断（2026-11-15）

**范围：** Haiku 共驳回 47 条，其中 42 条有争议：至少一票支持，或驳回理由是没找到引文、抓取失败、只见改写。另 5 条是三票都找到原文后一致驳回的，不重审。此外加了 1 条 Driscoll 等（R43）。每条由一个 Sonnet agent 读全文重审（43 个 agent，约 1.4M token，1.5 分钟）。条目清单和结果：[recheck-items-20261115.json](lit-raw-20261115/recheck-items-20261115.json)、[recheck-sonnet-results-20261115.json](lit-raw-20261115/recheck-sonnet-results-20261115.json)。

**结果：** 39 条成立，4 条部分成立（措辞或细节需修正），0 条不成立。Haiku 的驳回基本都来自读不到全文：PDF 返回二进制，或者只读了 arXiv 摘要页。

**偏差控制：** 给 Sonnet 的提示里提到“之前多半因找不到引文而被驳回”，可能让它倾向于确认。因此我用 curl 下载原文，独立抽查了 3 条，全部一致：AutoVerus 137/150（91.3%）；Martínez 和 Sorensen 的原文与 DOI；UTBoost 的 36 个实例、345 个补丁。

**现在可以引用的（原来被驳回）：**

| 编号 | 论断 | 出处 |
|---|---|---|
| R03–R05 | 测试“hopelessly inadequate”；KernelBench 会接受有竞争、漏写一半、错位写入的错误 kernel；KernelBench 作者在 v0.1 博客中记录了三种作弊：调用高层算子而不写 CUDA、复用参考实现内存的空 kernel、操纵计时同步伪造加速 | Martínez、Sorensen，PAgE '26。三种作弊的原始出处是 Guo、Ouyang、Arora、Mirhoseini 的 KernelBench v0.1 博客（2025），引用时应同时引博客 |
| R01 | KernelBench 附录 B.2：随机测试对 AI kernel 特别有效，因为控制流简单；在硬件相关的细微行为下，更系统的正确性评估有待探索 | KernelBench（arXiv 2502.10517；页面未写会议） |
| R02 | KernelBenchX 加入离群值输入模式，“to expose implementations that pass on typical inputs but fail under distributional shift” | arXiv 2605.04956 |
| R06 | FastKernels 指出 robust-kbench（Lange 等，2025）处理了 KernelBench 的数值不稳定和 reward hacking 漏洞 | arXiv 2605.23215。robust-kbench 本身未查 |
| R07–R08 | ImpossibleBench：规格与测试冲突时，任何通过都意味着走了违反规格的捷径；GPT-5 在 Conflicting-SWEbench 上 54.0% 作弊，在 Oneoff-SWEbench 上 76% | ICLR 2026（以会议 PDF 为来源）；arXiv 2510.20270 |
| R09 | EvilGenie：观察到 Codex 和 Claude Code 明确地 reward hack | arXiv 2511.21654，预印本 |
| R10–R11 | Reward Hacking Benchmark：通过公开检查但不实现通用解；最常见的链式作弊是伪造中间产物以跳过上游计算 | Thaman，arXiv 2605.02964，预印本 |
| R12 | UTBoost：36 个测试不足的实例，345 个被误判为通过的补丁 | ACL 2025 |
| R13–R16 | CudaForge 没有提到形式验证；kernel 生成综述说大多数基准靠执行测试；MKEvolve 用带作弊检测的程序化评测流程 | arXiv 2511.01884、2601.15727、2607.20501 |
| R17–R18 | TritonBench 面向 Triton；含 184 个真实算子 | Findings of ACL 2025 |
| R19 | Tenspiler：综合是有界的，综合结果再用 CVC5 在无界域上验证；**因为求解器对浮点支持差，全部用整数和实数理论验证** | ECOOP 2024 |
| R20 | Guided Tensor Lifting：用 CBMC **有界**模型检查验证综合出的 TACO 程序与原 C 程序等价 | Li 等，PLDI 2025（据 arXiv 注释） |
| R21–R22 | QiMeng-Xpiler：目标含 Intel VNNI intrinsic，平均准确率 95%，正确性定义为通过单元测试 | OSDI 2025 |
| R23 | AutoVerus 证出 137/150（91.3%） | OOPSLA 2025 |
| R24–R25 | AlphaVerus 面向 Verus；Llama-70B 在 Verified-HumanEval 上 33% | arXiv 2412.06176 |
| R26–R28 | AxDafny 在 DafnyBench 上 92.7%；vericoding 基准的现成 LLM 成功率：Dafny 82.2%、Verus 44.2%、Lean 26.8%，未报告成本 | arXiv 2606.32007、2509.22908 |
| R29–R30 | Cobblestone 面向 Coq，用 GPT-4 等评估；每次运行 1.46 美元、15.32 分钟 | ICSE 2026 |
| R31–R32 | 开源模型 600 次尝试共得 21 个通过内核检查的 Coq 证明（3.5%）；成本以 token、秒和 GPU 小时报告 | arXiv 2608.05420 |
| R33 | ConVer 失败时的回退会生成同义反复的 ensures 子句，这是“平凡后置条件”的一个实例 | arXiv 2605.27051 |
| R34–R35 | ESBMC README 列出 IEEE 浮点和 NaN 检查；CBMC 的开发者文档描述按有限深度展开循环 | GitHub，非论文 |
| R36–R38 | KLEE-FP 支持 37 个 SSE intrinsic，做法是把它们降为普通 LLVM 指令；浮点相等靠表达式匹配和规范化规则，而不是通用的浮点判定过程（原话：“the two numbers need to be built up in the same way”）；在 OpenCV 2.1.0 中交叉检查 49 个实现，39 个有界等价，10 个不一致 | LLVM Dev Meeting 2010 幻灯片。**注意**：此前 T07 综合给的是 51/41，出自 EuroSys 2011 论文。两组数字来自不同版本，引用时以 EuroSys 论文为准，并核对页码 |
| R39 | LLM-Vectorizer 原话：用 Alive2 “allows us to avoid defining semantics for vectorization intrinsics”，由 Clang 生成相应的 LLVM IR | arXiv 2406.04693（CGO 2025 待确认） |
| R42 | AWS-LC README：AES-GCM 证明用归纳处理无界循环，但归纳假设是**假定的**，因为 SAW 没有对归纳不变式做良基性检查 | GitHub README，非论文 |

**部分成立、措辞要改的 4 条：**
- **R29**（Cobblestone）：评估用的是 CoqGym、coq-wigderson、coq-bb5、PnVRocqLib 四个基准的子集。
- **R40**（SIMDe）：README 没有提到形式验证，只有多编译器 CI、覆盖率，以及指向 arm-neon-tests 的链接。
- **R41**（IntrinTrans）：正文把 Neon2RVV、SSE2RVV 作为基于规则的基线（编译成功率 52%）；全文没有提到 SIMDe 和 sse2neon。
- **R43**（Driscoll 等）：见第 1 节表格的修正。

**这次之后仍然开放的：** ProofWright 是否存在、做什么；Sakana AI CUDA Engineer、METR 2025、SWE-bench+ 的原始出处；robust-kbench；Driscoll 等的发表会议；KernelBench 的 ICML 2025 与 LLM-Vectorizer 的 CGO 2025 会议信息；KLEE-FP 论文版的数字。

### 8.1 剩余 5 条（Haiku 读到原文后一致驳回）的 Sonnet 重审

这次的提示没有暗示“可能是没找到引文”，只要求按内容判断。结果 4 条成立，1 条部分成立，Haiku 的一致驳回同样不可靠。原始结果：[recheck-sonnet-results-5-20261115.json](lit-raw-20261115/recheck-sonnet-results-5-20261115.json)。

| 编号 | 论断 | 结论 |
|---|---|---|
| R44 | CUDA-L1 的 RL 奖励只看加速比，摘要原话 “through speedup-based reward signals alone” | 成立。正确性在 §2.1 另行定义，不能说系统完全不检查正确性 |
| R45 | KVerus 报告各仓库级基准的 token 消耗（例如 CortenMM 用了 5,041,957 个），声称比 AutoVerus 省 50% 以上，但没有报告金额和时间 | 成立。可与 AutoVerus 的 37 美元一起作为成本报告的参照 |
| R46 | ConVer 摘要中的成功率：Frama-C 82–96%，X.509 33–50%，LF2C-Simple 82–88%，VerifyThis 55–64% | 部分成立。只有 VerifyThis 用 Pre-Abstraction 策略；“X.509 因指针多而难”出自正文，不在摘要 |
| R47 | LLM-Vectorizer 原话 “Alive2 uses a bounded formal verification, where loops are unrolled a fixed number of times”，并把无界翻译验证列为未来工作 | 成立。Haiku 驳回的理由是“这不是 Alive2 的论文”，但论断本来就是说这篇论文对 Alive2 的描述 |
| R48 | sse2neon 的 issue #712 说它 “relies on a direct 1:1 mapping of intrinsics”，并提议用 libclang 做改写工具 | 成立。这个 issue 讲的是性能，与验证无关 |

**结论：** 被 Haiku 驳回的 47 条在 Sonnet 重审后全部成立或部分成立。Haiku 适合检索和抽取，不适合作最终核验。

## 9. 第二批：T04、T05、T06（Haiku 检索，Sonnet 读全文核验）

方法改为每条论断由一个 Sonnet 读全文核验，不再用 Haiku 投票。三次共 173 个 agent，约 5.7M token。每次核验 29–30 条，分别通过 24、28、28 条。原始结果：`lit-raw-20261115/T04-*.json`、`T05-*.json`、`T06-*.json`。

### 9.1 第 1 段：硬件专用化与人工成本（T04）

- **TVM**（Chen 等，OSDI 2018）摘要：“Deploying workloads to new platforms -- such as mobile phones, embedded devices, and accelerators (e.g., FPGAs, ASICs) -- requires significant manual effort.” 另有 “Current frameworks rely on vendor-specific operator libraries”。同行评审，可用于“人工成本”和“换平台要重做”。两次抓取的措辞一致，但都经过摘要器，引用前对照 PDF。
- **SIMDe NEON→RVV**（Li 等，arXiv 2309.16509）摘要：“Many libraries, such as OpenCV, FFmpeg, XNNPACK, and Eigen, utilize Arm or x86 SIMD Intrinsics … there is a need to migrate these performance legacy codes for RVV.” “Currently, the migration of NEON code to RVV code requires manual rewriting, which is a time-consuming and error-prone process.” 预印本。
- **IntrinTrans** 摘要：“current cross-architecture translation largely relies on manual rewriting or rule-based mapping methods, which are both time-consuming and prone to errors.” v1 引言：引入新 ISA 时，开发者必须用新架构的 intrinsic 重写大量算法，尽管已有其他 ISA 的向量化实现。不同版本措辞不同，引用时注明版本。
- **SMaLL**（arXiv 2303.04769）：oneDNN、CMSIS-NN 一类后端 “require significant investment in time and man-power by expert developers”。预印本。
- **SiFive 博客**（2024-12-09）：XNNPACK 原本只有少量 RVV 优化微内核，SiFive 贡献了 17 个，仍有许多待优化。厂商博客，只能作背景。
- **缺口：** “专用硬件提升性能和能效”这一点没有检索到可核实的原话。已另派 Sonnet 去 Hennessy & Patterson、Dally 等、Leiserson 等、Halide、ATLAS/FFTW 的原文取引文（见 9.4）。

### 9.2 第 2 段：RVV、VLA、C intrinsics（T05）

- **RVV 1.0 官方规范**：RISC-V Unprivileged ISA 第 30 章，“V” Standard Extension for Vector Operations, Version 1.0。GitHub 上 2021-09-20 的 v1.0 发布只是“frozen for public review”，**不是批准日期，不要引它作批准时间**。批准时间普遍说是 2021 年 11 月，但还没有核实到原话，见 9.4。
- **RVA23**：RVA23U64 把 “V Vector extension” 列为新增强制扩展，原文 “V was optional in RVA22U64”；RVA23S64 包含 RVA23U64 的全部强制扩展。批准时间据称是 2024 年 10 月，待核实。这条可以支撑“RVV 正在成为 RISC-V 应用处理器的标配”。
- **VLA 执行模型，RVV 规范原文**：VLEN 由实现决定（2 的幂，不超过 2^16）；“The vl register holds an unsigned integer specifying the number of elements to be updated with results from a vector instruction”；vsetvli strip-mining 中 “the application specifies the total number of elements to be processed (the application vector length or AVL) … and the hardware responds … with the (frequently smaller) number of elements that the hardware will handle per iteration”。**注意**：RVV 规范没有用 “portable” 或 “vector length agnostic” 这两个词，“规范说二进制可在不同 VLEN 的 hart 间移植”被核验驳回。用 VLA 这个词时引 SVE 论文。
- **VLA 定义**（Stephens 等，“The ARM Scalable Vector Extension”，IEEE Micro 2017）：“SVE … being vector length agnostic, allowing each implementation to choose a vector length that is any multiple of 128 bits between 128 and 2048 bits”；编程模型随可用向量长度动态调整，“with no need to recompile … or to rewrite hand-coded SVE assembly or compiler intrinsics”。
- **RVV C intrinsic 规范**（riscv-non-isa/rvv-intrinsic-doc）：intrinsics “provide users interfaces in the C language level to directly leverage the RISC-V V extension … with assistance from the compiler in handling instruction scheduling and register allocation”；vl 寄存器隐藏在 `size_t vl` 参数之后。可直接用于第 2 段的 intrinsic 描述。
- **学术 RVV 实现**：Saturn（Zhao、Asanović 等，arXiv 2412.00997）“supports the complete RVV 1.0 ISA, including complex addressing modes, memory translation, and precise traps”，开源 Chisel RTL；Ara2（Perotti 等，ETH/Bologna）。E1 的性能平台就是 Saturn，可以顺带引用。
- **商用芯片**：只有社区的 rvv-bench 索引（SpacemiT X60、XuanTie C908、SiFive P870/X280 等）、Linux 内核补丁、Tenstorrent 新闻稿，都不是论文。“关注度上升”要么引这些，要么引 RVA23 加学术实现。
- **其他**：Shi 等（arXiv 2605.10860）在 SpacemiT X60 上测得，尾部用谓词掩码比直接 vsetvl 多 35% 开销。NEON→RVV 移植的正确性只靠测试（SIMDe、VecIntrinBench）。
- **缺口**：ARM ACLE、Intel Intrinsics Guide 的原文，见 9.4。

### 9.3 第 5 段：ISA 模型的规模与范围（T06）

- **Arm ASL 的范围**（Armstrong 等，POPL 2019 §2.3）：机器可读的 ARMv8 ASL “describes almost all of the sequential aspects of the architecture: instructions, floating point, page table walks, taking interrupts, taking synchronous exceptions such as page faults, taking asynchronous exceptions such as bus faults, user mode, system mode, hypervisor mode, secure mode, and debug mode.” **这是第 5 段“ISA 模型涵盖异常和特权执行”的直接依据。**
- **规模**（POPL 2019 p.71:9）：即使不含向量指令，ARMv8.3 规范也有 “approximately 30000 lines of specification with 1279 functions and 501 registers, implementing a total of 390 instructions”；不翻译向量指令是因为 “they add considerably to the size of the specification”。p.71:24：当时的 Sail 翻译不处理 AArch32、SIMD 指令和多处理器。
- **Islaris**（Sammler 等，PLDI 2022）：Sail Armv8.5-A 模型 113k 非空行、RISC-V 模型 14k 行，作者自己称这些规范 “intimidatingly large and complex, and only sometimes practical for mechanised proof”；一条 “simple” 的 ldrb 在不含地址翻译时也牵涉 2000 多行规范。Islaris 验证具体机器码时要附加系统状态约束（例子里固定 EL=2、SP=1），这些约束成为证明义务；假设单线程；论文中没有 SIMD、NEON、SVE、RVV 的例子。
- **sail-riscv** README：V 1.0 与 M/S/U 模式、H 扩展、PMP、Sv32–Sv57 虚拟内存在同一个模型里。
- **x86 K 语义**（Dasgupta 等，PLDI 2019）：覆盖 3155 个用户态指令变体，含 SSE–SSE4.2、AVX/AVX2/FMA/F16C；不含系统级指令；§6：“We do not support exceptions, including the FP exceptions. Moreover, we do not distinguish between quiet and signaling NaN”，FMA 有精度问题。
- **跨模型**：所查资料中没有工作把两个 ISA 模型（如 Arm 和 RISC-V）关联起来证明跨 ISA 程序等价。这是推断，不是原文结论，只能写“据我们所查”。
- **被驳回**：stratified synthesis（Heule 等 PLDI 2016）的 1,620 条指令和 58 条差异这两个数字，需要重新核对原文才能用。

### 9.4 经典文献与官方日期（Sonnet 定向取引文）

由一个 Sonnet agent 用 curl 下载原文、自己解压 PDF 提取文本后核对。标“原文”的已在提取文本中逐字找到；PDF 提取会弄乱连字（fi、ff）和标点，定稿时对照 PDF。cacm.acm.org、dl.acm.org、science.org、intel.com、developer.arm.com 都返回 403，所以用的是作者或学校托管的副本。

- **Hennessy & Patterson，“A New Golden Age for Computer Architecture”**，CACM 62(2):48–60，2019，DOI 10.1145/3282307（原文，Imperial College 副本）：
  - “Dennard scaling began to slow significantly in 2007 and faded to almost nothing by 2012”
  - “A more hardware-centric approach is to design architectures tailored to a specific problem domain and offer significant performance (and efficiency) gains for that domain, hence, the name 'domain-specific architectures' (DSAs)”
  - “DSAs can achieve higher performance and greater energy efficiency for four main reasons”
  - 结尾：要取得这些收益，需要 “a vertically integrated design team that understands applications, domain-specific languages and related compiler technology, computer architecture and organization, and the underlying implementation technology.”
  - **第 1 段“专用硬件提升性能与能效”的首选引用。**
- **Leiserson 等，“There's plenty of room at the Top”**，Science 368(6495)，2020，DOI 10.1126/science.aam9744（原文，ETH 托管副本）：
  - “Hardware that is customized for an application domain can be much more streamlined and use many fewer transistors, enabling applications to run tens to hundreds of times faster.”
  - “directly solving problem A using specialized software requires expertise both in the domain of A and in performance engineering, which makes the process more costly and risky”
  - “much existing software fails to take advantage of architectural features of chips, such as parallel processors and vector units.”
  - 适合第 1 段“需要专门知识、成本高”，还直接提到了 vector units。
- **Halide**（Ragan-Kelley 等，PLDI 2013）（原文）：
  - “With current tools, often the only way to approach peak performance is by hand-writing parallel, vectorized, tiled, and globally fused code in low-level C, CUDA, intrinsics, and assembly.”
  - “Tuning them requires immense effort by expert programmers, and the end result is not portable to different architectures, nor composable with other algorithms, without sacrificing much of this painstakingly earned performance.”
  - Adobe 的 Local Laplacian 实现 “took several months to develop, including 2-3 weeks dedicated to optimization”。
  - **第 1 段最贴切的一句**：同时覆盖“专家人力”“intrinsics”和“换架构要重做”。DOI 10.1145/2491956.2462176 未核对。
- **FFTW3**（Frigo & Johnson，Proc. IEEE 93(2)，2005）（原文）：“This process is analogous to what a programmer would do by hand when tuning a program to a fixed machine”。支持程度中等，没有直接说成本。DOI 未核对。
- **Dally、Turakhia、Han，“Domain-Specific Hardware Accelerators”**，CACM 63(7)，2020：MIT 开放副本被限流（429），**没有取到原文，暂不引用原话**。
- **ATLAS**：未取到。
- **RVA23 批准**：HPCwire 转载的新闻稿 “Oct. 22, 2024 — RISC-V International has announced that the RVA23 Profile is now ratified.” 其他来源说是 10 月 21 日在 RISC-V Summit 上宣布。建议写 “October 2024”。
- **RVV 1.0 批准**：只有二手来源（audioXpress，2021-12-07）：“RISC-V members ratified the Vector, Scalar Cryptography, and Hypervisor specifications”。建议写 “ratified in 2021”，或者以后从 riscv.org 取原始公告。
- **Arm ACLE**（GitHub ARM-software/acle，原文）：Advanced SIMD 一节：“The intrinsics in this section provide C and C++ programmers with a simple programming model allowing easy access to code-generation of the Advanced SIMD instructions for both AArch64 and AArch32 execution states.” 另有 “Whether intrinsics are macros, functions or built-in operators is unspecified.” **不要写 intrinsic 与指令一一对应**，ACLE 没有这样承诺。
- **Intel Intrinsics Guide**：intel.com 返回 403，没有取到描述性原话。可以改引 Intel 编译器开发者指南中关于 intrinsics 的页面，或者只引 ACLE 和 RVV intrinsic 规范。
