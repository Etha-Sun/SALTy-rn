# c02-dwconv-minmax：E1 f32-dwconv-minmax（难度：易）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守），再开始。

## 复用图里的记录（E1-PROOF-REUSE-MAP）
| f32-dwconv-minmax | QCP兼容改写 | 5/4 | 是（RVV语义；两侧循环兼容） | 5/5 | 可能有反例 | **medium** |

列含义：旧 NEON 相对 A 的状态 | 行/token 差异 | 旧 RVV 是否修复 | Bopt 用到的 intrinsic 在旧 RVV 中出现的个数 / 总数 | E1 预期 | 复用评级

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/f32-dwconv-minmax/`

## 监督者提示
- 旧 NEON 只改了 3 行循环语法，属于 QCP 兼容改写；`proof/coq/FmaModel.v` 可以复用。Bopt 有 `w += vl`，旧 RVV 是 packed4 且 NaN 传播的版本。
- 注意 FMA：A 用 vfma 还是 vmla？`-ffp-contract` 前提要核对，并写进 ledger。
- 推荐 effort：medium。
