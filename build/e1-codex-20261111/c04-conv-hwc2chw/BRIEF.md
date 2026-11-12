# c04-conv-hwc2chw：E1 f32-conv-hwc2chw（难度：难）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守），再开始。

## 复用图里的记录（E1-PROOF-REUSE-MAP）
| f32-conv-hwc2chw | QCP兼容大改 | 390/100 | 是（RVV语义；两侧兼容） | 1/16 | 可能有反例 | **low** |

列含义：旧 NEON 相对 A 的状态 | 行/token 差异 | 旧 RVV 是否修复 | Bopt 用到的 intrinsic 在旧 RVV 中出现的个数 / 总数 | E1 预期 | 复用评级

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/f32-conv-hwc2chw/`

## 监督者提示
- 为兼容 QCP 改动很大（390/100 行），旧包只覆盖 1/16，复用以 Coq 模型和反例分析为主。块宽依赖 VLEN 的硬编码，三种 VLEN 要分别处理。
- 先做第一阶段 PLAN，判断能不能做：如果 QCP 前端或规则工具挡路，先报告。
- 推荐 effort：high。
