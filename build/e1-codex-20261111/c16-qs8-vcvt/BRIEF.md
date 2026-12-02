# c16-qs8-vcvt：E1 qs8-vcvt（难度：中）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守，包括后面陆续追加的各节），再开始。

## 复用图记录
| qs8-vcvt | 语义修复 | 2/3 | 是（两侧） | 0/6 | 可能有反例 | **low** |

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/qs8-vcvt/`

## 监督者提示
- Bopt 有 BOPT-005（乘数截断，以及先截到 8 位再加零点）：主结果是原版不等价，修复变体 Bopt_fixed。参照 c15。

## 本批流程（11-12，提高效率）
先写 `work/PLAN.md`（差异、反例、复用、缺什么），**写完不用停**，直接往下做：第二阶段 a（在原版上用 QEMU 复现反例、做 L1 可达性）→ 第二阶段 b（证明、组装包、从空目录跑 check.py）。只在 E1-COMMON 列出的停止条件下才停。统一库用最新版：`build/e2e3-workers-20261106/intrinsics-v1.5/`；规则工具用仓库的 v1.18。
