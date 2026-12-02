# c31-qs8-rsum：E1 qs8-rsum（vegeta 证据丢失，在新服务器重做）

先读 `../E1-COMMON.zh-CN.md`（全部章节，含后来追加的），再读 `../E1-BATCH-NSV-20261129.zh-CN.md`（本批新服务器补充，优先级高于 E1-COMMON 中冲突的旧条目）。

## 旧包（复用来源）
- `build/qcp-kernel-framework/verification/qcp/verified/qs8-rsum/`（旧 NEON 对 B0；spec、Coq 模型、引理可复用，intrinsic 合同不可用）

## 监督者提示
- vegeta 记录：在 C-004（累加不溢出，见 CONDITIONS）下等价，已复检。

## 本轮
按 E1-BATCH-NSV 第 3 节的流程：先写 `work/PLAN.md`，写完继续做第二阶段，只在列出的停止条件下停。
