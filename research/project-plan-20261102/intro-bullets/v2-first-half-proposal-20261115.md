# Introduction 前半段（第 1–5 段）重排提案

2026-11-15。依据：[V2](v2-preconditions.md)、作者中文九段原稿（[INTRODUCTION-PROMPT](../vekto-ecoop-draft-20261104/author-input/INTRODUCTION-PROMPT.zh-CN.md)）、作者 11-15 口述的新思路，以及本轮文献调研。**这是提案，不覆盖 V2**；作者确认后再按 CHANGELOG 惯例写回 V2，并保存修改前副本和 diff。第 6–9 段不在本次范围内。

方括号里是建议的引用，只用来支撑论点，正文不转述被引文献的内容。文末表格列出每个引用的完整标题，以及读者看到标题能否看出它支撑什么。

---

**Paragraph 1: Hardware specialization and human effort**（第三版：恢复到约 5 句）

- Specialized hardware improves performance and energy efficiency. [H&P19, Leiserson20]
- Exploiting it requires kernels tailored to the hardware.
- Developers must understand the hardware, organize the computation, and tune performance, which has traditionally required substantial expert effort. [Halide13, Leiserson20]
- Supporting another architecture often requires repeating this work. [Halide13, TVM18]
- SIMD and vector units are a widely deployed form of this specialization in modern processors.（11-15 作者确认：去掉 “general-purpose processors and DSPs”，避免为 HVX 做防御性铺垫）

> 改动：第一版误把作者“第一段不必 motivate 太长”理解成要大幅缩短，压到了 3 条。第三版恢复到与 V2 相近的 5 条，并把原第 2 段开头的 “SIMD and vector extensions bring hardware specialization into …” 移到第 1 段末尾，作为过渡句。SALTyRN 也是这样衔接的：它在讲完硬件专用化和迁移成本后，用 “One widely deployed form of such specialization is the on-chip SIMD vector unit found in modern CPUs” 引出 NEON 和 RVV。

**Paragraph 2: Vector ISAs and the cost of migration**（第四版）

- Developers program these units through C intrinsics, which expose vector instructions inside ordinary C programs. [ACLE, RVV-intrinsics]
- Vector ISAs differ in vector width, in whether that width is fixed or chosen at runtime, and in instruction semantics. NEON, AVX, and Hexagon HVX operate on fixed-width vectors. RVV, ratified in 2021 and mandatory in the RVA23 profile, selects the number of active elements at runtime. [RVV-spec, RVA23, SVE17]
- Libraries such as XNNPACK therefore contain a separate implementation of each operation for each ISA, and coverage is uneven: RVV and HVX lack kernels that the NEON and AVX implementations already provide. This gap motivates reusing the existing implementations. [XNNPACK, SIMDe-RVV, IntrinTrans]
- Existing porting tools map each source intrinsic to target code. This keeps correctness local to each mapping, but when the target has wider vectors or a runtime vector length, the translated kernel cannot use them, because it keeps the vector width and loop structure of the source. [SIMDe-RVV, sse2neon, neon2rvv]
- Efficient translations instead restructure loops, tail handling, and accumulation, whether experts write them or tools generate them. Their correctness therefore depends on the whole kernel rather than on individual intrinsics.

> 第四版改动：RVV 的批准时间和 RVA23 移到第 2 条，与 RVV 的执行模型放在一起，第 3 条拆成两句。第 4 条限定为“目标向量更宽或长度在运行时确定时”，因为 sse2neon（SSE→NEON，同为 128 位）不存在宽度损失。第 5 条加上“无论由专家编写还是由工具生成”，为后文交叉核对人写的独立实现做铺垫。IntrinTrans 在第 2、3 段各引一次，作者认为可以。

**Paragraph 3: LLM agents and formal guarantees**（第四版）

- LLM-based agents increasingly write and optimize performance kernels. [KernelBench, Autocomp]
- They have also been applied to translating SIMD intrinsic kernels across ISAs, including from NEON to RVV. [IntrinTrans, SALTyRN]
- Agents combine hardware knowledge, instruction documentation, and execution feedback to perform the restructuring that efficient translations require. [Autocomp, SALTyRN]
- Optimizing against tests can produce kernels that pass the tests without preserving the intended behavior, for example by skipping required computation. [KBVerified, Martinez26]
- Existing work checks such kernels by testing [IntrinTrans, KernelBench] or by bounded equivalence checking [SALTyRN, LLM-Vectorizer]. In other settings, formal equivalence checking has been used for compiler translation validation [Pnueli98, Necula00] and for GPU kernels [Volta].
- Our goal is to establish formally that a translated SIMD kernel is equivalent to its source for all inputs permitted by the preconditions in the spec.

> 第四版改动：按作者意见，三档只列出，不逐一说明各自的不足，也不提 Volta 的实数建模；直接接“我们的目标是形式化证明”。删去末句的 “including IEEE floating-point behavior”（原来是为了和 Volta 对比，现在不需要）。

**Paragraph 4: Possible semantic foundations**（正文同 V2，只标引用）

- Comparing kernels across ISAs requires a shared basis for reasoning about their behavior.
- At the assembly level, ISA models describe instructions and architectural state. [Sail19]
- Sail and Islaris support reasoning at this level. [Sail19, Islaris22]
- At the IR level, vector operations can be expressed and verified using the IR's semantics.
- Alive2 and Rake demonstrate verification through intermediate representations. [Alive2, Rake, Minotaur]
- At the C level, semantic shims interpret intrinsics as C operations. [KLEE-FP]
- This turns SIMD kernel verification into C program verification.

> 改动：只加引用。Minotaur 可以和 Alive2 一起引（IR 层的 intrinsic 语义）。KLEE-FP 是“为 intrinsic 给出语义再检查程序”的早期先例，放在 C 层这一条，避免这条路线被看成我们首创。

**Paragraph 5: Why we choose C**（第四版：理由改为“便于人审查”）

- We aim to prove equivalent outputs for all inputs satisfying the preconditions in the spec.
- At the assembly level, this requires ISA models that describe registers, memory, control flow, and instruction behavior. Each ISA has its own model, so comparing kernels across ISAs first requires a correspondence between the models. These models also cover exception handling and privileged execution, which are outside the scope of kernel verification. [Sail19, Islaris22]
- At the IR level, the proof concerns the code that the compiler produces, together with the semantics of the IR, rather than the C code that developers wrote. [Alive2]
- In both cases, the objects that must be checked differ from what kernel developers read and review: C programs that call intrinsics, whose behavior the vendors document intrinsic by intrinsic. [ACLE, RVV-intrinsics]
- We therefore verify at the C level, so that the intrinsic semantics, the specification, and the verified code all stay in the form that experts already review.
- We give each supported intrinsic an explicit C definition of its numerical and memory behavior, and human experts review these definitions against the ISA documentation.
- Using these definitions, existing C verification tools can prove the equivalence of the two kernels.

> 第四版改动：按作者意见，选 C 层的主要理由改为“便于人审查”：开发者熟悉、也擅长审查 C intrinsic 代码，整个机制（intrinsic 语义、spec、被验证的代码）都在这一层。汇编层的理由保留 V2 的两点（ISA 模型之间要建立对应；模型涵盖异常和特权执行），“定宽对 VLA”一般化为“每个 ISA 各有模型”，因为 NEON 和 AVX 也分属两套模型。新增 IR 层一句：证明对象是编译器产生的代码和 IR 语义，而不是开发者写的 C 代码。首句保留（作者要求第 7 点先不动），也没有加入差分测试。第 4 条中“厂商逐个 intrinsic 写文档”指 ACLE 和 RVV intrinsic 规范这类文档，事实上成立；“开发者阅读、审查的是 C intrinsic 代码”是论点，不是引文。

---

## 引用表

“读者能否看出”指读者只看到引用、不读原文时，能否猜到它支撑这句话。不能的，正文需要加半个分句说明。

| 键 | 完整标题 | 发表处 | 支撑什么 | 读者能否看出 | 核实状态 |
|---|---|---|---|---|---|
| H&P19 | A New Golden Age for Computer Architecture | CACM 2019 | 专用架构带来性能与能效 | 能 | 原文已核 |
| Leiserson20 | There's Plenty of Room at the Top: What Will Drive Computer Performance after Moore's Law? | Science 2020 | 硬件专用化；性能工程需要专门知识 | 能 | 原文已核 |
| Halide13 | Halide: A Language and Compiler for Optimizing Parallelism, Locality, and Recomputation in Image Processing Pipelines | PLDI 2013 | 手写 intrinsics 代码需要专家大量投入，且不能跨架构移植 | 部分能：标题讲的是 Halide 本身，但它是这类论点的常见引用 | 原文已核 |
| TVM18 | TVM: An Automated End-to-End Optimizing Compiler for Deep Learning | OSDI 2018 | 部署到新硬件需要大量人工 | 部分能 | 摘要已核 |
| RVV-spec | “V” Standard Extension for Vector Operations, Version 1.0（RISC-V Unprivileged ISA） | RISC-V International | RVV 定义；vl 在运行时确定 | 能 | 原文已核 |
| RVA23 | RVA23 Profiles, Version 1.0 | RISC-V International，2024 年 10 月批准 | V 扩展成为强制 | 能 | 原文已核 |
| Saturn | Instruction Scheduling in the Saturn Vector Unit | arXiv 2024 | 学术界完整实现 RVV 1.0 | 部分能 | 原文已核；可选 |
| SVE17 | The ARM Scalable Vector Extension | IEEE Micro 2017 | “vector length agnostic”一词的出处 | 能 | 原文已核 |
| ACLE | Arm C Language Extensions | Arm 文档 | NEON intrinsics 让 C 程序生成 Advanced SIMD 指令 | 能 | 原文已核 |
| RVV-intrinsics | RISC-V Vector C Intrinsic Specification | RISC-V 文档 | intrinsics 在 C 层暴露 V 扩展 | 能 | 原文已核 |
| SIMDe-RVV | SIMD Everywhere Optimization from ARM NEON to RISC-V Vector Extensions | arXiv 2023 | NEON→RVV 迁移需求；逐个 intrinsic 映射 | 能 | 原文已核；预印本 |
| neon2rvv | neon2rvv（GitHub 项目） | 开源项目 | 逐个 intrinsic 映射的例子 | 能 | 只确认存在，可换成 sse2neon 或只引 SIMDe |
| sse2neon | sse2neon（GitHub 项目） | 开源项目 | SSE→NEON 的逐个 intrinsic 映射；issue #712 说一对一映射限制性能 | 能 | issue 原文已核 |
| XNNPACK | XNNPACK（Google 开源库） | 开源项目 | 为每个 ISA 分别维护 intrinsic 实现 | 能 | 项目固定提交已审计 |
| IntrinTrans | IntrinTrans: LLM-based Intrinsic Code Translator for RISC-V Vector | arXiv 2025 | LLM 做 NEON→RVV 翻译；正确性靠测试 | 能 | 原文已核；预印本 |
| SALTyRN | SALTyRN（博客与 README） | 2026，非论文 | LLM 翻译加优化；有界等价检查 | 能 | 已核 |
| KernelBench | KernelBench: Can LLMs Write Efficient GPU Kernels? | arXiv 2025（ICML 2025 待核） | LLM 写 kernel；以测试判定正确 | 能 | 原文已核 |
| Autocomp | Autocomp（草稿 bib 已有） | arXiv 2025 | LLM 结合硬件知识和反馈优化 kernel | 部分能 | 草稿已引；本轮未重核 |
| KBVerified | KernelBench-Verified: Do LLM-Generated Kernels Actually Beat PyTorch? | arXiv 2026 | 模型硬编码特定输入、跳过计算 | 能 | 原文已核；预印本 |
| Martinez26 | The Next Frontier for AI-Generated Kernels: Correctness | PAgE '26 | 测试不足以保证 AI kernel 的正确性 | 能 | 原文已核 |
| LLM-Vectorizer | LLM-Vectorizer: LLM-based Verified Loop Vectorizer | arXiv 2024（CGO 2025 待核） | 用 Alive2 做有界验证 | 能 | 原文已核 |
| Pnueli98 | Translation Validation | TACAS 1998 | 对每次翻译结果做验证的经典概念 | 能 | **元数据待用 DBLP 核对** |
| Necula00 | Translation Validation for an Optimizing Compiler | PLDI 2000 | 同上，针对优化编译器 | 能 | **元数据待核** |
| Volta | Equivalence Checking of ML GPU Kernels | arXiv 2025 | 对 GPU kernel 做形式化等价检查，实数语义 | 能 | 原文已核；会议未确认 |
| Sail19 | ISA Semantics for ARMv8-A, RISC-V, and CHERI-MIPS | POPL 2019 | ISA 模型覆盖异常、特权模式等；规模大 | 能 | 原文已核 |
| Islaris22 | Islaris: Verification of Machine Code Against Authoritative ISA Semantics | PLDI 2022 | 基于 ISA 模型验证机器码；模型庞大 | 能 | 原文已核 |
| Alive2 | Alive2: Bounded Translation Validation for LLVM | PLDI 2021 | IR 层验证 | 能 | 11-13 已核 |
| Rake | Rake（ASPLOS 2022） | ASPLOS 2022 | IR 层 / HVX 指令选择 | 部分能 | 11-13 已核 |
| Minotaur | Minotaur: A SIMD-Oriented Synthesizing Superoptimizer | OOPSLA 2024 | 为 x86 intrinsic 定义语义 | 不能：标题看不出，需要半句说明 | 11-13 已核 |
| KLEE-FP | Symbolic Crosschecking of Floating-Point and SIMD Code | EuroSys 2011 | 为 SSE intrinsic 定义语义并检查 SIMD 代码 | 能 | 原文已核 |
