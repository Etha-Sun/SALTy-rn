# c18-qs8-vmul：E1 qs8-vmul-minmax-fp32（难度：中）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守，包括后面陆续追加的各节），再开始。

## 复用图记录
| qs8-vmul-minmax-fp32 | 与A相同 | 0/0 | 是（仅RVV） | 1/11 | 可能有反例 | **medium** |

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/qs8-vmul-minmax-fp32/`

## 监督者提示
- DIV-003：两边的舍入策略不同，结果最多差 1，在 XNNPACK tester 的 ±1 容差以内。**监督者默认做法**：主结果用严格比较（原版不等价，给出反例）；另外做一个容差 ±1 观察关系下的结果，标 `[VEKTO-R-候选]`，等用户最后确认。

## 本批流程（11-12，提高效率）
先写 `work/PLAN.md`（差异、反例、复用、缺什么），**写完不用停**，直接往下做：第二阶段 a（在原版上用 QEMU 复现反例、做 L1 可达性）→ 第二阶段 b（证明、组装包、从空目录跑 check.py）。只在 E1-COMMON 列出的停止条件下才停。统一库用最新版：`build/e2e3-workers-20261106/intrinsics-v1.5/`；规则工具用仓库的 v1.18。
