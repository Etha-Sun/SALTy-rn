# c31 qs8-rsum 执行计划（2026-11-29）

已完整读取 BRIEF、E1-COMMON（含追加章节）和 E1-BATCH-NSV。冲突项按本批补充：统一库 v1.7.3；开发 jobs=8，最终门禁 jobs=32；QCP 64 GiB、coqc 32 GiB，均有外层 timeout；只写本 work，不提交。实际分支 vekto，仓库已有大量无关改动，保持原状。

## 源码与语义

A/Bopt 使用 impl 内冻结副本，未读取 kernels/target。A 每 2048 字节分块，每个 int16 lane 加 256 个 int8，再 pairwise widening 到 int32。尾部读 16 字节并乘 0/1 mask，需输入 n 后至多 15 字节可读（本轮只作静态分析）。固定 ARM64 路径用 vaddvq_s32。

Bopt 的 e8m2/e16m4/e32m8 容量相同，分别为 VLEN/4 个元素（32/64/128）。每块至多 256 次向量载入，16 位中间和保留尾 lane；下一块第一次载入与前一块 drain 交错。最终 m8→m4→m2→m1 折叠再水平归约。证明需覆盖合法 vsetvl 选择，不能只假定 min(AVL,VLMAX)。

两侧均在最后执行有符号 *output += sum。采用既有 C-004：0<n≤2^24，Init−128n≥INT32_MIN，Init+127n≤INT32_MAX；C-018 输入输出分离。共同输出为数学整数 Init+sum(input)，保持输入、params 及 frame。不能继承旧包覆盖全部 Init 的模加规格/语义修复。

## 潜在反例与检查点

- C-004 外最后标量加法可能无 C 定义，不能作为已证不等价；不修改 A/Bopt。
- 检查 2048、256×VLMAX 及其相邻长度，短 vl 的 tail preservation、流水 drain 和三级 vget 偏移。
- 输入字节可取全部 int8；params 非空；原版差分执行原函数体，标量 oracle 用 int64 后检查 C-004，不制造访问范围实验。

## 复用清单

- 旧 qs8-rsum/proof/coq 的 Model.v、IntegerFacts.v、VectorFacts.v、PrefixFacts.v、NeonFacts.v、NeonTailFacts.v：复用求和拼接、signed32 模运算与范围、pairwise 归约数学引理。先审依赖再编译，不直接复用旧 intrinsic 合同、旧 .vo 或通过收据。
- 旧 NeonProgramModel/NeonInnerLoop/NeonOuterLoop：作为循环不变量参考；最终标量写回须改用 C-004 的无溢出推导。
- 旧 RvvProgramModel 对应 B0，不能当 Bopt 程序证明；新流水不变量和折叠对应关系需要重做。
- c09 qs8-rdsum 的 proof/check.py：合同一致性/负控、B1、调用闭包、Assumptions、公开 witness 门禁结构；适配新服务器资源记录，不沿用旧绝对工具路径和资源上限。
- c14 pkg 的 pkg-only 搬移布局。当前工具必须整体 vendor 到 pkg/tools-vendor 并钉哈希。
- intrinsic 只用统一库 intrinsics-v1.7.3，MANIFEST 哈希见 audit/intrinsics.json。

## 阶段与工作量

1. 本 PLAN 后继续第二阶段，先核查统一库覆盖。
2. 库齐全后做原版 C/QEMU 差分（三种 VLEN），再工具 lowering、合同逐字检查与负控；旧证明只复用数学部分。
3. 证明 A、Bopt 和公开 wrapper，编译策略、假设白名单与 B1，组装可搬移 pkg；分阶段检查用 jobs=8，最终空目录及搬移门禁用 jobs=32。

预计库齐全后约 1–2 个开发日（估计，非实际验证耗时），复用数学引理可省去约三分之一手写工作，但无受控成本对照，不能作为实验加速数字。任何单次预计超过两小时运行交监督者。

## 覆盖核查结果

v1.7.3 缺少 A 的 pairwise widening、byte multiply、horizontal sum，以及 Bopt 的 tail-undisturbed widening 和 m8→m1 signed32 折叠/归约合同。详见 REQUEST-INTRINSIC.md 与可重跑 audit_intrinsics.py。这是本批第 3.4 节明确停止条件；写完本计划后已继续完成覆盖审计，发现缺项后停止证明，不在包内补合同。

## v1.7.4 续跑更新

已按 MSG-LIB174 和 MSG-RESUME-NSV 完整重读最新共同要求、本批补充及本计划/REPORT。后续库版本改为 v1.7.4，上述 v1.7.3 缺项是历史状态，14项已全部补齐。继续第二阶段，不因工作量或旧额度停止线停下。当前数学证明和函数体VC开发进度见 REPORT，最终交付要求不变。

## 当前执行队列

1. 完成 RVV128 当前冷编译；保留首次失败状态，已修正 pipeline_init_2 的脚本变量名。
2. 检查全部接口装配和假设；不同 VLEN 复用同一套参数化源码，最终分别从实际生成目标编译，不以替换文本本身充当证明。
3. 对包封印哈希后执行完整 jobs32 门禁，修复实际门禁失败，再在仅复制 pkg 的另一路径完整复检。
4. 更新 REPORT/README 为实际结果；在两个完整门禁 rc=0 前，均保持未交付口径。

## 最终状态（2026-11-30）

已完成。主门禁 runs/gate-final-r2 与仅复制pkg后的 relocation/check-run 均 jobs32、rc=0、partial=false；两份封印输入哈希一致。最终证据、条件、范围和重试历史见 REPORT.md。无待裁定条件、修复变体或后台验证任务。
