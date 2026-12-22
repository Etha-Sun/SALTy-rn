# 统一库缺项：u8-vclamp / intrinsics-v1.7.3

2026-11-29。请求监督者在统一只读库补齐后发布版本；本包不自行定义合同。

完整检索 intrinsics-v1.7.3 的文本源，以下两个名字均无匹配。rvv_contracts_vlen{128,256,512}.h 有 e8m8 load/store、vsetvl 和 vv_tu min/max，但不能用这些不同签名代替 vx intrinsic。

| intrinsic | 冻结 Bopt 调用 | 建议语义 |
|---|---|---|
| `__riscv_vmaxu_vx_u8m8(vuint8m8_t, uint8_t, size_t)` | 循环与 drain 的下界钳位（第 71、89 行） | 对 active lanes 作 unsigned byte max(vector[i], scalar)，输出保持 VLMAX 长度；inactive lanes 按库既定 tail-agnostic 规则建模，不要求硬件为零。 |
| `__riscv_vminu_vx_u8m8(vuint8m8_t, uint8_t, size_t)` | 循环与 drain 的上界钳位（第 72、90 行） | 同上，对 active lanes 作 unsigned byte min(vector[i], scalar)。 |

需要 VLEN128/256/512、SEW8、LMUL8（VLMAX 分别为 128/256/512）对应指针形式合同、模型定义和既定差分覆盖，类型与其他 e8m8 intrinsic 保持一致。无 mask，vstart=0，0≤vl≤VLMAX。不要把 scalar 当作 uint32 字段读数：从参数布局读值和转 uint8 属于 kernel C 语义。

停止边界：本轮只完成原版 C/QEMU 诊断与修复提案，不启动依赖缺失合同的 QCP 证明。另见 FIX-PROPOSAL.md 的独立审批要求。
