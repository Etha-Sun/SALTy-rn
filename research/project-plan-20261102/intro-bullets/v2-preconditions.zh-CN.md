# Introduction V2 bullet points：中文对照版

2026-11-15 由 [v2-preconditions.md](v2-preconditions.md) 翻译。目标是易读：逐条翻译，不增删论点，不调整顺序，也不改英文原文。〔译注〕只解释术语，不是对逻辑的意见。英文原文仍以 `v2-preconditions.md` 为准。

---

**第 1 段：硬件专用化与人力成本**

- 专用硬件能提升性能和能效。
- 要发挥这些硬件能力，需要针对硬件定制的 kernel。
- 开发和优化这些 kernel，传统上需要大量人力。
- 开发者必须理解硬件，组织计算，并调优性能。
- 换一个架构，往往要把这些工作再做一遍。

**第 2 段：CPU SIMD、RVV 与 C intrinsics**

- SIMD 和向量单元把硬件专用化带进了现代 CPU。
- RVV 是一个比较新的向量扩展，关注度正在上升。〔译注：RVV 即 RISC-V Vector extension。〕
- 要发挥 RVV 的能力就需要高效的 kernel，这促使人们复用已有的 SIMD 实现。
- 这些架构的执行模型不同：NEON 使用固定宽度的向量，而 RVV 在运行时选择实际处理的向量长度。〔译注：RVV 这种方式称为 vector-length agnostic（VLA）。〕
- C intrinsics 让普通 C 程序可以直接使用向量指令。〔译注：intrinsic 是编译器提供的、对应某条或某几条向量指令的 C 函数。〕
- 程序员把 C 的控制流和向量操作组合起来，编译器再把它们翻译成硬件指令。
- 这样开发者不用整份 kernel 都写汇编，也能用上向量硬件。

**第 3 段：agent 优化与正确性**

- C intrinsics 为 agent 生成和优化 SIMD kernel 提供了一个实用的接口。
- intrinsic 的说明文档和硬件知识指导这些变换。
- 近期工作已经在 kernel 翻译和优化上展示了这种做法。
- agent 可能利用测试覆盖的漏洞：测试通过了，但没有保持预期的行为。
- 现有工作用测试和形式化验证来检查，包括有界等价检查。〔译注：有界，指只在给定的输入规模、循环展开次数或硬件参数之内检查。〕
- 我们的目标是：对 spec 前置条件允许的所有输入，证明等价。

**第 4 段：可能的语义基础**

- 跨 ISA 比较 kernel，需要一个共同的基础来推理它们的行为。
- 在汇编层，ISA 模型描述指令和体系结构状态。
- Sail 和 Islaris 支持这一层的推理。
- 在 IR 层，向量操作可以用 IR 的语义来表达和验证。〔译注：IR 即编译器中间表示，例如 LLVM IR。〕
- Alive2 和 Rake 展示了通过中间表示进行验证。
- 在 C 层，semantic shim 把 intrinsic 解释为 C 操作。〔译注：semantic shim 指为每个 intrinsic 写的一段 C 语义定义，用来替换原 intrinsic。〕
- 这样，SIMD kernel 的验证就变成了 C 程序的验证。

**第 5 段：为什么选择 C 层**

- 我们的目标是：对所有满足 spec 前置条件的输入，证明输出等价。
- 在汇编层证明等价，需要 ISA 模型，并要推理寄存器、内存、控制流和指令行为。
- 固定宽度 SIMD 和与向量长度无关的执行由不同的 ISA 模型描述。要比较这两类 kernel，需要先在这两个模型之间建立对应关系。
- ISA 模型也过于详细。它们还涵盖异常处理和特权态执行，而这些不在我们的 kernel 验证范围之内。
- 我们选择 C 层，以便直接对 kernel 的源代码进行推理。
- 我们为每个支持的 intrinsic 给出明确的 C 定义，描述它的数值行为和内存行为。
- 由人类专家对照 ISA 文档审核这些定义。
- 有了这些定义，就可以用现有的 C 验证工具证明两个 kernel 等价。

**第 6 段：Vekto 框架**

- 我们提出 Vekto，一个检查跨 ISA kernel 等价性的框架。
- 可复用的 C semantic shim 覆盖所支持的 NEON、RVV、AVX 和 Hexagon HVX intrinsic。
- 每对 kernel 使用相应的 shim，以及一份共同的输出 spec。
- QCP 为带注解的 C 程序生成验证条件。〔译注：验证条件即 VC，是需要证明的逻辑命题。〕
- 这些条件涵盖循环不变式、内存访问和后置条件。
- 实现、spec 和证明三者保持分离。
- agent 要么完成证明，要么针对没证出来的证明义务去寻找具体反例。

**第 7 段：人工审核与修复**

- 人类专家只需要审核等价性 spec 和验证反馈。
- 验证发现反例时，专家判断它在预期的使用条件下是否可能出现。
- 如果是 spec 漏写了必要的输入约束，专家就补上相应的前置条件，同时不排除合法输入。
- 否则，就根据反例修复实现，并尽量保住性能。
- 修复后的 kernel 再重新验证。

**第 8 段：三类应用**

- 我们认为这个等价性验证框架有三类有用的下游任务。

（1. 验证优化后的 kernel 和程序）

- 检查优化后的 kernel 或程序是否保持了参考实现的行为，可以在同一 ISA 内，也可以跨 ISA。
- agent 可能利用测试的漏洞，写出更快但改变了预期行为的代码。
- 对 spec 允许的所有输入证明等价，有助于防范这种 reward hacking。

（2. 跨 ISA 翻译 kernel）

- 现有的 NEON 和 AVX 库里，有经过多年开发、维护和优化的实现。
- 当 RVV 或 HVX 的库缺少某个操作时，这些实现可以作为翻译的起点。
- 人工移植并检查这些 kernel，需要大量工程投入。
- 我们的框架支持翻译，并附带一份证明：在 spec 前置条件下，目标 kernel 保持源 kernel 的行为。
- 这可以减少逐个检查翻译结果所需的人工。

（3. 交叉核对已有实现）

- 库中可能为不同 ISA 各自独立实现了同一个操作。
- 我们直接比较这些实现，判断它们在相同前置条件下输出是否等价。
- 当它们不一致时，具体反例会指出是哪些输入、哪种指令行为造成了差异。
- 专家随后判断这一差异是库的要求所允许的，还是一个 bug。

**第 9 段：评估**

- 在多个 ISA 和多种验证任务上评估 Vekto。
- 使用 SALTyRN 中的 35 对 NEON 参考 kernel 及其最终优化的 RVV 译文，必要时修复 RVV 实现，并验证它们的等价性。
- 报告 **[TBD]** 对通过验证的 kernel，以及相对手写 RVV 基线 **[TBD]** 的加速比。
- 把 **[TBD]** 个操作从现有的 AVX 实现翻译到缺少这些操作的 RVV 和 HVX 库，并验证它们与 AVX 实现等价。
- 交叉核对 XNNPACK 中对应的实现，报告 **[TBD]** 处不一致及上游处理结果。
- 把评估扩展到一个应用级 SIMD 程序（候选为 softmax）：把 NEON 实现翻译并优化为 RVV，并验证二者等价。
- 报告相对同一程序的手写 RVV 实现 **[TBD]** 的加速比。
- 报告验证时间、token 成本、实现改动，以及修复前后的性能。

---

## 附：之前的中文版本在哪里

- **你写的中文九段原稿（2026-11-04）：** [author-input/INTRODUCTION-PROMPT.zh-CN.md](../vekto-ecoop-draft-20261104/author-input/INTRODUCTION-PROMPT.zh-CN.md) 第一节。第三节之后还逐字保存了你之后的修改意见，包括“第一段说明任务难、不必提 agent”、“先 motivate RVV 的影响力再说迁移挑战”、“段末不要突兀”、“不要连字符造词”等。V1/V2 bullet 是从这份原稿整理出来的。
- **同目录的 [INTRODUCTION-RESET-CONTEXT.zh-CN.md](../vekto-ecoop-draft-20261104/author-input/INTRODUCTION-RESET-CONTEXT.zh-CN.md)：** 助手对上述要求的归纳，不是你的原话。
- **[vekto-paper-draft-20261103/paper.zh-CN.md](../vekto-paper-draft-20261103/paper.zh-CN.md) 的“1. 引言”：** 助手在 11-03 写的中文讨论稿，早于你的九段原稿，叙述线不同，数字是模拟的，只作历史参考。
- **[vekto-ecoop-draft-20261104/review/](../vekto-ecoop-draft-20261104/review/) 下的三轮 REVIEW：** 当时按“一段英文译文、一段你的原文”对照呈现的审阅记录。

## 附：两篇范文 Introduction 的段落骨架（只描述范文，不和 V2 对照）

**TopoVerus**（arXiv 2611.13627，“Curriculum Proof Repair with Learned Counterexamples”）

1. 形式化验证的价值和代价；LM 自动化了其中一部分，降低了门槛（集中引用一批工作）。
2. 现有范式是 verifier-in-the-loop，并说明它怎么运转；类比人工调试。However：验证器反馈很粗，举具体报错 “postcondition not satisfied”，所以修复脆弱，也浪费 token。
3. 现有方法从几个方向弥补粗反馈（逐类列出并引用）。While effective：各自留下了什么缺口（工程代价、泛化、信号稀疏）。
4. 更好的信号是 source-level counterexample：先定义它，再说明为什么有用、经典验证里的地位、近期 LM 工作。Unfortunately：生成有用的反例需要什么，所以现有方法代价高；另外先修哪个也说不清。
5. **Our approach.** 我们提出什么；核心想法；给定输入后具体生成什么；怎么训练；As a result，与已有做法的区别。
6. 这一表述带来的关键技术挑战（信号稀疏、延迟、对顺序敏感），以及用什么设计解决。
7. **Results.** 主结果数字、对最强基线的提升、在哪类设置提升最大、消融、可迁移性、代码发布。

**ExVerus**（arXiv 2603.25810）

1. LLM 在形式化验证上的进展；为什么证明生成适合 LLM（输出可被检查）。
2. 为什么聚焦 Verus：已用于哪些真实系统。
3. 现有 Verus 证明生成的做法；However：报错粗；现有补救（人工规则、合成数据）各自的代价，给出具体数字。
4. **Actionable feedback – counterexamples.** 反例在传统验证中的作用。
5. **Challenges in obtaining Verus counterexamples.** First、Second 两条具体技术原因。
6. **Our approach.** 核心洞见，Concretely 怎么做，额外设计。
7. **Results.** 平均提升、难 benchmark 上的提升、鲁棒性、成本和速度。

两篇的共同形式：每段 5–8 句；段首用加粗的 run-in 标题（Our approach.、Results. 等）；没有单独的贡献列表；先引一批工作，再用一个具体报错或例子点出缺口。
