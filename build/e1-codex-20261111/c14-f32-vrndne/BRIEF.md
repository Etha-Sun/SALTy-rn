# c14-f32-vrndne：E1 f32-vrndne（难度：中）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守，包括后面陆续追加的各节），再开始。

## 复用图记录
| f32-vrndne | 与A相同 | 0/0 | 否 | 2/8 | 等价可能成立（需新引理） | **medium** |

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/f32-vrndne/`

## 监督者提示
- vegeta 时期卡在缺少一条覆盖全部 binary32 的数值桥接定理（round-to-nearest-even 的两种实现等价），已暂停。先看统一库里 vrndnq/vfcvt 等的合同，评估这条定理怎么证。如果需要的定理太大，就在 PLAN 里估好工作量后停下。

## 本批流程（11-12，提高效率）
先写 `work/PLAN.md`（差异、反例、复用、缺什么），**写完不用停**，直接往下做：第二阶段 a（在原版上用 QEMU 复现反例、做 L1 可达性）→ 第二阶段 b（证明、组装包、从空目录跑 check.py）。只在 E1-COMMON 列出的停止条件下才停。统一库用最新版：`build/e2e3-workers-20261106/intrinsics-v1.5/`；规则工具用仓库的 v1.18。
