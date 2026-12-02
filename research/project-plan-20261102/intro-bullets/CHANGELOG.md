# Introduction bullet points 版本记录

## v1-original.md

从对话中的第一份完整九段 bullet points 恢复，作为本轮回退基线。未采用后来整段简化的版本。

## v2-preconditions.md（当前版本，2026-11-04）

仅修改两处 calling contract 表述：

- 第 3 段：the calling contract → the preconditions in the spec。
- 第 5 段：explicit calling contracts → the preconditions in the spec。

其他正文保持与 v1 完全相同。没有加入后续版本的 “Verify the same optimized code used in performance measurements.”。第 4 段保留作者指定的 “Comparing kernels across ISAs requires a shared basis for reasoning about their behavior.”。

完整差异见 v1-to-v2.diff。本轮未修改 LaTeX 论文。

后续编辑从当前版本复制为新版本，并记录逐行 diff；不要覆盖历史版本或进行未经要求的顺带改写。

## v3-assembly-scope.md（2026-11-04）

只修改第五段。按作者指定，以对话中“assembly 缺点是不是太少”之前的六条版本为基础，仅新增一条 exception handling / privileged execution 的范围说明。没有采用后来加入的“编译展开”“证明离源码更远”等论点。

输入取自作者已编辑的 v2 文件，包含 `kernel outputs (memory access...)` 和 `Assembly-level proving involves ...`。完整保存为 v2-before-v3.md，避免覆盖或丢失作者修改。其他八段与此输入逐字相同。差异见 v2-to-v3.diff。未修改 LaTeX 论文。

## v4-isa-models.md（当前版本，2026-11-04）

仅替换第五段的一条 assembly 描述，改为两条：分别说明 NEON/RVV 使用不同 ISA 模型，以及证明需要关联这些状态并对应固定宽度 SIMD 与 VLA 的计算。exception handling / privileged execution 及其余内容均未修改。

以作者当前已编辑的 v3 为输入，完整保存在 v3-before-v4.md；保留作者对第 3、6 段的修改。差异见 v3-to-v4.diff。检查确认本次只有一行删除、两行新增，其他八段逐字相同。未修改 LaTeX 论文。

## 直接更新 V2（当前工作文件，2026-11-04）

按作者要求，将确认后的第五段写回 v2-preconditions.md，其他八段保留 V2 原文。后续在 V2 上编辑，不再另开工作版本。修改前副本为 v2-before-paragraph5-update.md，差异见 v2-paragraph5-update.diff。V3/V4 仅作历史记录。

## V2：调整 assembly 的三个逻辑点（2026-11-04）

按作者要求，仅修改第五段的三条 assembly 说明：ISA 模型中的寄存器、内存、控制流与指令行为；NEON 和 RVV 两个模型之间的对应关系；验证范围之外的异常处理与特权执行。其余内容保持不变。修改前副本为 `v2-before-assembly-three-points.md`，差异见 `v2-assembly-three-points.diff`。

## V2：按作者确认更新第七段（20261104-173029）

突出专家只需审核等价性 spec 与验证反馈，再根据反例补充前置条件或修复实现并重新验证。仅修改第七段。修改前副本：`v2-before-paragraph7-20261104-173029.md`；差异：`v2-paragraph7-20261104-173029.diff`。

## V2：补全第八段三个任务的动机与价值（20261104-173504）

按作者原始中文批注，补回同 ISA／跨 ISA 的 kernel 和程序优化验证、测试漏洞与 reward hacking、已有实现的复用与人工迁移成本，以及跨 ISA 实现的直接比较、具体反例和修复用途。仅修改第八段，尚未完成的实验不写为已有结果。修改前副本：`v2-before-paragraph8-20261104-173504.md`；差异：`v2-paragraph8-20261104-173504.diff`。

## V2 中文对照版（2026-11-15）

新增 `v2-preconditions.zh-CN.md`：逐条翻译 V2，不改英文原文，不增删论点；附录给出之前中文版本的位置和两篇范文（TopoVerus、ExVerus）Introduction 的段落骨架。同日新增文献速览 `LIT-BRIEF-20261115.zh-CN.md`。

## 前半段重排提案（2026-11-15）

新增 `v2-first-half-proposal-20261115.md`：根据作者 11-15 口述思路重排第 1–3 段（第 1 段缩短；第 2 段加入“逐个 intrinsic 映射正确但慢，高效迁移需要重写结构”；第 3 段改为 LLM 写 kernel → 测试被钻空子 → 现有约束分三档 → 目标），第 4、5 段只加引用。文末附引用表。**V2 未改动**，待作者确认后再写回。
- 同日第二版：第 2 段改为不只讲 NEON→RVV（三个差异维度；HVX 是定宽的；processors and DSPs；删去 “gaining adoption”，改为 RVV 2021 年批准、RVA23 中强制；HVX 只说库覆盖不全）。附 SALTyRN 等的措辞对照。
- 同日第三版：第 1 段恢复到 5 条（第一版误缩成 3 条），原第 2 段首句移到第 1 段末尾作过渡；第 2 段由 7 条合并为 5 条。
- 同日第四版（作者 11-15 意见）：第 3 段三档只列出，不逐一说明不足，不提 Volta 的实数建模；第 5 段选 C 层的理由改为“便于人审查”，补上 IR 层一句，ISA 模型论点一般化；第 2 段 RVV 批准时间挪到第 2 条，第 4 条限定适用情形，第 5 条加“专家或工具”。第 5 段首句保留，未加差分测试。第三版备份在 lit-raw-20261115/v2-first-half-proposal-20261115.v3-backup.md。

## Overleaf 正文（2026-11-15）

第 1–4 段已推送到 Overleaf（build/overleaf-vekto，提交 7df567e、39af0e9、fec8428）。之后以 Overleaf 上的 `section/1_introduction.tex` 为准；本目录的提案文件不再逐句同步。fec8428 按独立 reviewer 的防御性写作审查修改了四处：RVA23 挪到覆盖率那句并删去批准年份；删去 “whether experts write them or tools generate them”；translation validation 与 GPU 那句改成支撑目标的正面陈述；intrinsic 语义的引用并入 IR 层那句。“for all inputs permitted by the preconditions in the specification” 保留作者 V2 的写法。
- 第 1、2 段重写并推送（参考 SALTyRN 第一段的“专用化导致碎片化，因此需要重写”的逻辑；SIMD 句放回第 2 段开头；第 2 段删去 ISA 列举、XNNPACK 名称和 RVA23）。依据：独立 reviewer 的段落划分审查。草稿在 build/overleaf-staging/intro-p1p2-v6.tex。
- 第 3 段按 TopoVerus 逻辑重写并推送（先交代测试是验收手段，再点 reward hacking；新增 kernelbenchblog、wang2026kernelbenchx、li2025cudal1 三条 bib）。
- 第 2 段（vector length、边界情况、逐 intrinsic 移植）与第 3 段（去掉无依据的 take over、not correct by construction，合并测试与 reward hacking）已推送：0027a9c、395799a。
