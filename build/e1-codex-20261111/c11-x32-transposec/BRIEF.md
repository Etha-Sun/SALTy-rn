# c11-x32-transposec：E1 x32-transposec（难度：难）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守，包括后面陆续追加的各节），再开始。

## 复用图记录

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/x32-transposec/`

## 监督者提示
- 条件 C-006/C-022（宽、高都 ≥ 1）。E3 里 W26 刚做完同族的 4x4 NEON tbl128 对 SSE（R47 加上用户签字的 `bh = bh;` 补丁），可以大量复用：`build/e2e3-workers-20261106/rechecks/w26x/pkg`。NEON 侧之前因 QCP-006 受阻，现在按人工补丁流程处理。

## 本批流程（11-12，提高效率）
先写 `work/PLAN.md`（差异、反例、复用、缺什么），**写完不用停**，直接往下做：第二阶段 a（在原版上用 QEMU 复现反例、做 L1 可达性）→ 第二阶段 b（证明、组装包、从空目录跑 check.py）。只在 E1-COMMON 列出的停止条件下才停。统一库用最新版：`build/e2e3-workers-20261106/intrinsics-v1.5/`；规则工具用仓库的 v1.18。
