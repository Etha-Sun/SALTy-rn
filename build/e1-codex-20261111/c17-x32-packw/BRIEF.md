# c17-x32-packw：E1 x32-packw-gemm-goi（难度：难）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守，包括后面陆续追加的各节），再开始。

## 复用图记录
| x32-packw-gemm-goi | QCP兼容大改 | 102/34 | 否 | 0/8 | 需前提/观察决策 | **medium** |

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/x32-packw-gemm-goi/`

## 监督者提示
- 当时搁置的问题：Bopt 把 NR2 尾块的填充区写成 0，A 保留原值。**监督者默认做法**：按 L1 去查 XNNPACK 的 gemm 会不会读取填充区。会读，填充区就算可观察输出，于是 A≠Bopt，按 bug 处理；不会读，就把填充区排除出观察关系，写明依据，标 `[VEKTO-R-候选]`。

## 本批流程（11-12，提高效率）
先写 `work/PLAN.md`（差异、反例、复用、缺什么），**写完不用停**，直接往下做：第二阶段 a（在原版上用 QEMU 复现反例、做 L1 可达性）→ 第二阶段 b（证明、组装包、从空目录跑 check.py）。只在 E1-COMMON 列出的停止条件下才停。统一库用最新版：`build/e2e3-workers-20261106/intrinsics-v1.5/`；规则工具用仓库的 v1.18。
