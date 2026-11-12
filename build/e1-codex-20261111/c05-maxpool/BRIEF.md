# c05-maxpool：E1 f32-maxpool（难度：难）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守），再开始。

## 复用图里的记录（E1-PROOF-REUSE-MAP）
| f32-maxpool | 语义修复 | 73/91 | 是（两侧） | 2/5 | 可能有反例 | **medium** |

列含义：旧 NEON 相对 A 的状态 | 行/token 差异 | 旧 RVV 是否修复 | Bopt 用到的 intrinsic 在旧 RVV 中出现的个数 / 总数 | E1 预期 | 复用评级

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/f32-maxpool/`

## 监督者提示
- 规则工具 v1.15 **拒绝了 NEON 的 A**，在 `--isa neon` 默认配置下 1 次拒绝。第一阶段先查清拒绝原因（工具的 lowering.json 里有原因），提出需要的规则，交监督者安排；在此之前不要绕开工具。
- 旧包的 `proof/coq/Model.v` 用精确比特（mp_arm_bits/mp_rvv_bits），可以复用。旧 NEON 做过 64 位计数、NaN 优先树等修复，A 是原样，可能出现反例。
- 推荐 effort：high。
