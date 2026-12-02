# 相关工作调研素材（供 Introduction 与 Related Work 使用）

2026-11-13 整理。两轮 deep-research 工作流：第一轮核实 25 条结论（全部 3 票一致通过），第二轮核实 25 条（22 条通过，3 条被驳回）；另由监督者直接查询 GitHub API 核实 XNNPACK PR #11839。

使用须知：

- **“否 / 未见 / 无”多为缺席推断**：论文没提到，不等于作者明说没有。正文引用时写“据我们所查”。
- **标 2-1 的条目定稿前需复核原文。**
- **关于 Vekto 自身的描述**来自项目自述，不是外部证据。
- **尚未覆盖的方向见第 6 节**，在这些方向上不能写“无人做过”。

## 1. 总体结论

在已核实的相关工作中，没有一项在 C intrinsics 层对 NEON / RVV / x86 / HVX kernel 做**整 kernel、任意长度**的跨 ISA 等价证明。现有工作分为四档：

1. **仅测试**：IntrinTrans、SIMDe NEON→RVV。
2. **有界符号检查**：SALTyRN（界在输入规模、VLEN、参数）；LLM-Vectorizer、VecTrans、Alive2、Minotaur（界在循环展开或无循环片段）。
3. **表达式级综合时验证**：Rake、Hydride，仅整数。
4. **无界演绎证明，但单 ISA**：Islaris、s2n-bignum 及其关系 Hoare 逻辑、Churchill 等 PLDI'19。

**最接近的竞争工作**：

- **SALTyRN**：同一问题、同一批 35 个 XNNPACK kernel、同为 C intrinsics 层，但只做有界检查。作者把任意长度与任意向量配置下的等价列为未来工作。
- **Minotaur**：“人工 intrinsic 语义 + 差分测试”方法的先例。
- **s2n-bignum 的关系 Hoare 逻辑**：在机器码层做无界的同架构等价。

## 2. 对照表

| 工作 | 验证层次 | 保证强度 | 跨 ISA | RVV VLA | HVX | 浮点 | 自动化 |
|---|---|---|---|---|---|---|---|
| SALTyRN（2026，博客 + README） | C intrinsics → SMT（cvc5） | 有界：固定输入规模 / VLEN / 参数 | 是（NEON→RVV） | 否，固定 VLEN | 否 | 浮点族需限输入范围；编码方式未核实 | 全自动 |
| IntrinTrans（arXiv 2510.10119） | C intrinsics | 仅编译 + 测试（QEMU VLEN 128/256） | 是 | 测两个 VLEN | 否 | 未讨论 | 自动 |
| SIMDe NEON→RVV（arXiv 2309.16509） | intrinsic 头文件映射 | 仅单元测试（Spike） | 是 | 否，fixed-vlen 属性，LMUL=1 | 否 | 未讨论 | — |
| LLM-Vectorizer（arXiv 2406.04693） | 标量 C → AVX2，经 LLVM IR | Alive2 有界展开；TSVC 149 个中 57 个判定等价 | 否 | 否 | 否 | 数据集只有整数 | 自动 |
| VecTrans（arXiv 2503.19449） | C 源码重构 → 编译器向量化 | 单元测试 + Alive2 有界 | 否 | 否 | 否 | — | 自动 |
| Alive2（PLDI 2021） | LLVM IR | 无循环函数是完整证明；循环有界展开 | 否 | 否 | 否 | — | 全自动 |
| Minotaur（OOPSLA 2024） | LLVM IR + 165 个 x86 intrinsic 语义 | 无循环片段 | 否 | 否 | 否 | 仅整数、非访存 | 全自动 |
| Rake（ASPLOS 2022） | Halide IR → HVX 指令选择 | 表达式级，固定 lane 数 | 否 | 否 | 是 | 仅整数 | 自动综合 |
| Hydride（ASPLOS 2024） | 指令选择综合（x86 / ARM / HVX） | 表达式级 | 否（多目标，但不比较实现） | 无 RVV 后端 | 是 | 仅整数；不处理内存指令 | 自动综合 |
| Islaris（PLDI 2022） | 机器码 + Sail ISA 模型 | 演绎证明（Coq / Iris） | 否（2-1） | 未见 | 否 | 未见 | 半自动 |
| s2n-bignum 及 CAV 2025 关系 Hoare 逻辑 | 机器码 + HOL Light ISA 模型 | 演绎证明，含循环不变式 | 否：等价对是同架构内的例程（2-1） | 否 | 否 | 未见 | 交互式 + 战术 |
| Churchill 等（PLDI 2019） | x86-64 机器码 | 数据驱动不变式 + SMT，无界；不能处理重排无界多次写的变换 | 否 | 否 | 否 | — | 较高自动化 |
| Barthe 等 product programs（FM 2011）、PEC（PLDI 2009） | 源程序 / 变换规则 | 演绎证明 / 规则级证明 | 否 | 否 | 否 | — | 半自动 |
| **Vekto（项目自述）** | C intrinsics + 人审 C 语义 + QCP / Coq | 显式前置条件下任意长度，或给出确切反例 | 是（NEON / RVV / x86 / HVX） | 否，固定 VLEN profile | 是 | 是（NaN、符号零、FMA、累加顺序） | LLM 写证明，人审 spec 与反例 |

## 3. 可安全引用的论断（附出处）

**动机：测试与有界检查不够**

1. **SALTyRN 只做有界检查。**作者自述 RVV 输出在固定的输入规模、VLEN 和参数下被接受为与 NEON 等价，并把“moving beyond bounded verification toward equivalence across arbitrary input lengths and vector configurations”列为未来工作。
   - [RISE 博客 2026-07-27](https://riseproject.dev/2026/07/27/saltyrn-turning-neon-kernels-into-fast-verified-rvv-code-with-llms/)
   - [SALTy-rn README](https://github.com/keaganchern/SALTy-rn)
   - 注意：这两处不是同行评审论文。“vector configurations”指 VLEN 还是 LMUL/SEW 有歧义。
2. **VecTrans 报告了一个漏报案例**：TSVC s481 同时通过单元测试和 Alive2，但语义错误；作者承认 Alive2 “can only perform bounded loop checking”。这只是一例，不能推广成比率。[arXiv 2503.19449](https://arxiv.org/pdf/2503.19449)
3. **LLM-Vectorizer 作者承认有界展开会漏 bug**（“bugs that manifest only in a large number of unrolling may be missed”），并把 unbounded translation validation 列为未来工作。TSVC 149 个循环中 57 个判定等价，61 个不等价，31 个无结论。[arXiv 2406.04693](https://arxiv.org/pdf/2406.04693)，核实记录称发表于 CGO 2025，引用前需确认。
4. **Alive2 的有界性来自其摘要原话**：“unrolling loops up to some bound, which means there are circumstances in which it misses bugs”。向量化一例需要展开 64 次。[PLDI 2021](https://users.cs.utah.edu/~regehr/alive2-pldi21.pdf)，作者名单引用前需对照原文。
5. **IntrinTrans（NEON→RVV）以通过全部测试为正确性判据。**[arXiv 2510.10119](https://arxiv.org/pdf/2510.10119)

**语义基础的选择（对应 Introduction 第 4、5 段）**

6. **Islaris** 自称“the first system to support verification of machine code above these complete and authoritative real-world ISA specifications”，目标是具体机器码。[PLDI 2022](https://www.cl.cam.ac.uk/~pes20/2022-pldi-islaris.pdf)
7. **Sail RISC-V 模型**已被 RISC-V International 采纳，README 列出 V 扩展 v1.0 以及 Zve\*、Zvl32b–Zvl65536b，可导出到 Isabelle、Rocq、Lean。[riscv/sail-riscv](https://github.com/riscv/sail-riscv)，2026-11-13 核实。
8. **Sail POPL 2019**：ARMv8-A 模型由 ARM 内部的 ASL 定义自动翻译而来。[POPL 2019](https://www.cl.cam.ac.uk/~pes20/sail/sail-popl2019.pdf)
9. **s2n-bignum 的 ISA 模型只覆盖用户态**：顺序、单核，只建模通用寄存器与 SIMD 寄存器；ARM 和 x86 各自有证明。[SOUNDNESS.md](https://github.com/awslabs/s2n-bignum/blob/main/SOUNDNESS.md)
10. **s2n-bignum 的关系 Hoare 逻辑**证明了“optimized and verification-friendly routines”之间的等价，等价对都是同架构内的例程。Mazzucato 等，CAV 2025，[arXiv 2505.14348](https://arxiv.org/abs/2505.14348)
11. **Minotaur** 为 165 个 SSE/AVX/AVX2/AVX-512 intrinsic 建立 Alive2 语义，靠随机差分测试发现了作者自己初版定义里的错误。这是 Vekto“人审语义 + 逐比特差分测试”的直接先例。Liu、Mada、Regehr，OOPSLA 2024，[arXiv 2306.00229](https://arxiv.org/pdf/2306.00229)
12. **Rake** 的 HVX 语义是作者在 Racket 中手写的解释器，论文没有报告用硬件做差分校验。这说明手写 intrinsic 语义作为可信基有先例。[ASPLOS 2022](https://people.eecs.berkeley.edu/~akcheung/papers/asplos22.pdf)
13. **Hydride** 原文：“Like Rake, Hydride only supports integer instructions; floating-point is left to future work”。[ASPLOS 2024](https://hydride.cs.illinois.edu/files/2024/05/Hydride.pdf)

**程序等价方法**

14. **Churchill 等**明示的局限：“we cannot reason about transformations that reorder an unbounded number of memory writes”。他们在 x86-64 上验证了向量化 strlen 和 TSVC 派生基准。[PLDI 2019](https://theory.stanford.edu/~aiken/publications/papers/pldi19.pdf)
15. **Barthe 等**：product program 组合同步与异步步，把关系验证归约为标准验证；作者认为 cross-product 只适用于结构等价的程序（写作时应注明是作者观点）。[FM 2011 长版](https://software.imdea.org/~ckunz/rellog/long-rellog.pdf)
16. **PEC** 一次性证明变换规则正确，对象是 DSL 中的优化规则，不是具体 kernel 对。[PLDI 2009](https://cseweb.ucsd.edu/~lerner/papers/pldi09-pec.pdf)

**真实库中的跨 ISA 问题**

17. **[google/XNNPACK#11839](https://github.com/google/XNNPACK/pull/11839)**，2026-10-29 合并，改了 41 个文件。它把 RVV 的 `rsum`、`rsum2`、`rminmax`、`raddstoreexpminusmax` 累加器改为 `_tu`，`f16-vlrelu` 改为 `_mu`。根因是不带后缀的 RVV intrinsic 默认 tail/mask-agnostic。

## 4. 不能说的话

- **不能说“首个 SIMD 跨 ISA 等价验证”**：SALTyRN 已做有界的跨 ISA 等价。
- **“首个任意长度跨 ISA kernel 证明”最多写成“据我们所知”**：Vale、HACL\*、Jasmin、KEQ、CryptoLine 和 D/E 方向都没有核实。
- **不能说 Vekto 支持 VLA / 任意 VLEN**：当前固定 VLEN profile，这一点与 SALTyRN、SIMDe 同档。
- **不能说 Sail 是“golden reference”或“没有 SMT 后端”**：Isla 本身就基于 SMT。
- **不能说 s2n-bignum 证明了 x86 / ARM 等价，或证明了任意长度 AES-XTS**：AES-XTS 博客中的顶层定理有 `16 ≤ len ≤ 224` 的上界，单位未核实。
- **不能引用 Minotaur 的具体 bug 数**：论文中前后不一。
- **XNN-003（RVV rmax/rmin 族 tail-agnostic 累加器）不能写成未报告的新 bug**：与 XNNPACK#11839 同根因、同修法，且上游修复范围更宽。只能写“独立发现，上游已于 2026-10-29 修复”。我们固定的提交 `867d5a34` 早于这次修复。
- **被驳回的三条不要引用**：
  - s2n-bignum 的 ISA 模型手写、仅靠协同仿真缓解；
  - Sail 2019 的非公开 ARMv8.3 模型省略向量指令；**（2026-11-15 更正：这条驳回是错的。POPL 2019 原文 p.71:9 写有 “we opted to not translate the vector instructions (they add considerably to the size of the specification)”，经 Sonnet 读全文核实，见 RELATED-WORK-RESEARCH-20261115 第 9 节。可以引用。）**
  - Barthe 等用数组循环不变式实现无界等价、部分义务用 Coq。

## 5. 审稿人可能的质疑与回应素材

| 质疑 | 可用素材 |
|---|---|
| 和 SALTyRN 有什么区别？ | 有界 vs 任意长度（作者自列为未来工作）；E1 在同一批 kernel 上找到的 NaN、累加顺序、计数类型差异 |
| intrinsic 的 C 语义靠人审，可信吗？ | Minotaur、Rake 也是手写语义；Minotaur 靠差分测试纠正了自己的错误；Vekto 每个合同都做逐比特差分测试 |
| 为什么不用 Sail / Islaris？ | Islaris 面向具体机器码、单 ISA；跨 ISA 需要在两个 ISA 模型之间建立对应关系 |
| 为什么不用全自动的方法？ | Alive2 系是有界的；Churchill 等无法处理重排无界多次写；product program 也不是全自动 |
| 固定 VLEN | 如实承认；相关工作同样固定 VLEN |
| LLM 写证明的成本 | 需要用 E1–E3 的时间和 token 台账回应；尚无外部对照数据 |

## 6. 尚未覆盖的方向（两轮均无核实结论）

- **D**：Autocomp、neon2rvv、sse2rvv、Diospyros、Isaria、Halide 重写规则验证；LLM 写证明的工作（AutoVerus、VST-A、QCP 原论文、Rango、Cobblestone）；LLM 生成 kernel 的 reward hacking（如 KernelBench 作弊）。
  - 其中 reward hacking 直接支撑 Introduction 第 3 段和第 8 段 (1) 的动机，优先补。
- **E**：XNNPACK 之外的库（ONNX Runtime MLAS、ruy、Eigen）里的跨 ISA 数值不一致，以及 NaN、fmin/fmax、FMA 相关 issue。XNN-001、XNN-004 和 NaN 类是否已被上游处理，也还没查。
- **A / B / C 的剩余部分**：
  - A：Vale、HACL\*、Jasmin、CryptoLine、Fiat Crypto、KEQ、ASLi；
  - B：Intel 伪代码机械化、RVV intrinsics 形式模型、NaN/FMA/fmin-fmax 跨 ISA 差异；
  - C：Godlin & Strichman regression verification、CBMC/ESBMC、Trivet。
