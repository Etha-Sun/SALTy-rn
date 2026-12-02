# c10-qu8-rdsum：E1 qu8-rdsum（难度：难）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守，包括后面陆续追加的各节），再开始。

## 复用图记录
| qu8-rdsum | 语义修复 | 18/11 | 是（两侧） | 7/10 | 等价可能成立（需新引理） | **medium** |

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/qu8-rdsum/`

## 监督者提示
- 原版 A 有 XNN-002（rows 被截断成 int，rows ≥ 2^31 时跳过计算），修复变体 V-005（A_fixed 把 rows 改成 size_t）在 QEMU 上验证过。注意 QCP-017：不要用 unsigned 转 signed 的写法。NEON 侧之前被 QCP 崩溃挡住，处理方式同 c09。

## 本批流程（11-12，提高效率）
先写 `work/PLAN.md`（差异、反例、复用、缺什么），**写完不用停**，直接往下做：第二阶段 a（在原版上用 QEMU 复现反例、做 L1 可达性）→ 第二阶段 b（证明、组装包、从空目录跑 check.py）。只在 E1-COMMON 列出的停止条件下才停。统一库用最新版：`build/e2e3-workers-20261106/intrinsics-v1.5/`；规则工具用仓库的 v1.18。
