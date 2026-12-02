# c12-f32-f16-vcvt：E1 f32-f16-vcvt（难度：易）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守，包括后面陆续追加的各节），再开始。

## 复用图记录
| f32-f16-vcvt | QCP兼容改写 | 4/2 | 否 | 13/14 | 可能有反例 | **medium** |

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/f32-f16-vcvt/`

## 监督者提示
- Bopt 有 BOPT-002（去掉了 NaN 分支，qNaN 变成 Inf）：主结果是原版不等价，修复变体 V-002 Bopt_fixed 恢复 NaN 路径。旧包复用很高（13/14）。

## 本批流程（11-12，提高效率）
先写 `work/PLAN.md`（差异、反例、复用、缺什么），**写完不用停**，直接往下做：第二阶段 a（在原版上用 QEMU 复现反例、做 L1 可达性）→ 第二阶段 b（证明、组装包、从空目录跑 check.py）。只在 E1-COMMON 列出的停止条件下才停。统一库用最新版：`build/e2e3-workers-20261106/intrinsics-v1.5/`；规则工具用仓库的 v1.18。
