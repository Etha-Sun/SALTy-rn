# c30-u8-vclamp：E1 u8-vclamp（vegeta 证据丢失，在新服务器重做）

先读 `../E1-COMMON.zh-CN.md`（全部章节，含后来追加的），再读 `../E1-BATCH-NSV-20261129.zh-CN.md`（本批新服务器补充，优先级高于 E1-COMMON 中冲突的旧条目）。

## 旧包（复用来源）
- `build/qcp-kernel-framework/verification/qcp/verified/u8-vclamp/`（旧 NEON 对 B0；spec、Coq 模型、引理可复用，intrinsic 合同不可用）

## 监督者提示
- vegeta 记录：XNN-001 的 u8 版 + BOPT-001（Bopt 读 params 布局与 XNNPACK 不同，顺序正常的上下界下也输出 0）。前者用 C-019；后者若属实是 Bopt 真 bug，按最小修复政策先交 FIX-PROPOSAL.md。

## 本轮
按 E1-BATCH-NSV 第 3 节的流程：先写 `work/PLAN.md`，写完继续做第二阶段，只在列出的停止条件下停。
