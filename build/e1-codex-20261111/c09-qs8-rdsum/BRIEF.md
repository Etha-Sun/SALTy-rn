# c09-qs8-rdsum：E1 qs8-rdsum（难度：难）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守，包括后面陆续追加的各节），再开始。

## 复用图记录
| qs8-rdsum | 语义修复 | 16/14 | 是（两侧） | 8/8 | 可能成立（需定A的UB口径） | **medium** |

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/qs8-rdsum/`

## 监督者提示
- vegeta 时期定过 C-005（逐通道累加不溢出，与 C-004 同一形式），NEON 侧当时因 QCP 崩溃（QCP-004/006 类）而受阻。现在有 X-C 写法、R39 do-while 去壳；如果仍然崩溃，就按人工补丁流程（用户逐个签字，见 E1-COMMON 和 W26 的先例），补丁写好就停下交监督者预审。

## 本批流程（11-12，提高效率）
先写 `work/PLAN.md`（差异、反例、复用、缺什么），**写完不用停**，直接往下做：第二阶段 a（在原版上用 QEMU 复现反例、做 L1 可达性）→ 第二阶段 b（证明、组装包、从空目录跑 check.py）。只在 E1-COMMON 列出的停止条件下才停。统一库用最新版：`build/e2e3-workers-20261106/intrinsics-v1.5/`；规则工具用仓库的 v1.18。
