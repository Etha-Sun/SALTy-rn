# c07-argmaxpool：E1 f32-argmaxpool（难度：难）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守），再开始。

## 复用图里的记录（E1-PROOF-REUSE-MAP）
| f32-argmaxpool | 语义修复 | 78/46 | 是（两侧） | 0/7 | 可能有反例 | **low** |

列含义：旧 NEON 相对 A 的状态 | 行/token 差异 | 旧 RVV 是否修复 | Bopt 用到的 intrinsic 在旧 RVV 中出现的个数 / 总数 | E1 预期 | 复用评级

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/f32-argmaxpool/`

## 监督者提示
- 规则工具 v1.15 **拒绝了 NEON 的 A**。A 已知有两个问题：size_t 被截成 `int k`，尾部会读未初始化的 lane。大概率出现反例，先做 L1 判断。
- 旧包覆盖 0/7，有 PUBLIC_CALLER 分析可以参考。
- 推荐 effort：high。
