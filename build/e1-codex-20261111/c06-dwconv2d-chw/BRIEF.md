# c06-dwconv2d-chw：E1 f32-dwconv2d-chw（难度：难）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守），再开始。

## 复用图里的记录（E1-PROOF-REUSE-MAP）

列含义：旧 NEON 相对 A 的状态 | 行/token 差异 | 旧 RVV 是否修复 | Bopt 用到的 intrinsic 在旧 RVV 中出现的个数 / 总数 | E1 预期 | 复用评级

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/f32-dwconv2d-chw/`

## 监督者提示
- 为兼容 QCP 改动很大（156/112 行），旧包覆盖 0/9。先做第一阶段 PLAN，评估可行性。
- 推荐 effort：high。

## 本批流程（11-12）
先写 `work/PLAN.md`，**写完不用停**，直接往下做第二阶段 a 和 b。只在 E1-COMMON 列出的停止条件下才停。统一库用 v1.5，规则工具用 v1.18。QCP-006 走人工补丁流程（用户逐个签字）。
