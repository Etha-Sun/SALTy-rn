# round 最新最小候选的持久输入

plain/ 的 25 项文件逐一来自原 v04 frozen，原路径和 hash 保存在 inputs.json。proof.patch 为本轮 round-exact-instance，SHA `2f82e15536919cd431d5291789a0b30ace1a1023f5217e9eed5f267b76fae609`；controls.c 固定原已完成运行的三项正反控制。

从仓库根执行 `python3 experiments/kernel-wave3/f16-round/round-latest-case/prepare.py /tmp/全新目录`。脚本检查持久源与 proof/control hash、严格应用 patch、恢复原 runtime assert 的文件/行号，再验证普通 C 和 public spec。已实际重建为 5609 tokens；18 项运行 C/header/control 与原已完成输入逐字相同，见 reconstruction-review.json。原 completed command/result 路径文本保持原样。

运行仍须显式选择 `sqrt/model-native32-direct/frama-c.py` 及其对应 lock、config、share、Bytes profile；这个独立 direct codec 环境不等于原 v6 精确 share。plain/ 内旧 float_model_lock.json 只保留原 frozen 输入来源，不是当前实际模型锁。历史 1500/1674 不继承到新环境；目前最小候选仅完整 vget2 9/9、globals 14/14，并未证明整核。

round-main-handoff-v1/v2 是另存的 caller 诊断，不会改本目录固定 proof 和源。所有目录均不修改正式 verified 包或 manifest。
