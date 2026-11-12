# c03-gemm-igemm：E1 f32-gemm-minmax f32-igemm-minmax（难度：中）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守），再开始。

## 复用图里的记录（E1-PROOF-REUSE-MAP）
| f32-gemm-minmax | QCP兼容改写 | 177/3 | 是（仅RVV） | 5/10 | 可能有反例 | **medium** |
| f32-igemm-minmax | QCP兼容改写 | 10/5 | 是（RVV语义；两侧去restrict） | 4/6 | 可能有反例 | **medium** |

列含义：旧 NEON 相对 A 的状态 | 行/token 差异 | 旧 RVV 是否修复 | Bopt 用到的 intrinsic 在旧 RVV 中出现的个数 / 总数 | E1 预期 | 复用评级

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/f32-gemm-minmax/`
- `build/qcp-kernel-framework/verification/qcp/verified/f32-igemm-minmax/`

## 监督者提示
- 两题共用 `GemmSpec/FmaModel.v` 和 `IntrinsicModel.v`（4 个 gemm 包里的这两个文件相同）。先做 gemm，再复用到 igemm。
- 旧 NEON 是做过 NaN 钳位修复的版本，A 是原样，所以 A 这一侧要重证，预计会出现 NaN 类反例，按 P-NaN 的决定处理。
- 11-05 的分诊结论：igemm 在 harness 中失败，原因是 harness 按 VLMAX 打包权重，而 Bopt 固定用 NR 布局。权重要按正确的 NR 布局打包。
- 推荐 effort：high。
