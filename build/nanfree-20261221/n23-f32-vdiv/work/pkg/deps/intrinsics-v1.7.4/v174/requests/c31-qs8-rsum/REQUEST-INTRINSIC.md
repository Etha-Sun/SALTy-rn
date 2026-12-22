# c31：请求补充统一 intrinsic 库

2026-11-29。目标是未改动的 qs8-rsum A/Bopt，固定 VLEN=128/256/512。核查库为 `build/e2e3-workers-20261106/intrinsics-v1.7.3/`，MANIFEST-v173.json SHA256 为 `aaec895034abbae96dab3a4edc7fddcbf5a40987087d2ccc7143f0e6cb6bc276`。

按 E1-COMMON 统一库规则和 E1-BATCH-NSV 第 3.4 节，缺合同后停止，不在本包定义替代合同。以下仅是建议语义，交库维护者审定；不是已经验证的合同。

## NEON（ARM64 必需）

源码为 `impl/qs8-rsum.A-neon.c`；需要库的 out-parameter 形式 `qcpo_<name>`，cell 仍用无符号比特模式，signed 解码交 Coq 模型。

| intrinsic | 行号 | 建议语义 |
| --- | --- | --- |
| vpadalq_s8 | 32,42,48 | 8 个结果 lane：旧 signed16 accumulator 加相邻两个 signed8 lane 的数学和，结果取低 16 位 |
| vpadalq_s16 | 34,50 | 4 个结果 lane：旧 signed32 accumulator 加相邻两个 signed16 lane 的数学和，结果取低 32 位 |
| vmulq_s8 | 47 | 16 个 lane 独立相乘，保留低 8 位；当前用途为乘 0/1 mask |
| vaddvq_s32 | 53 | 4 个 signed32 lane 相加，取低 32 位再解释为 signed32 标量 |

非 ARM64 分支还用 vget_high_s32、vpadd_s32、vget_lane_s32，当前选定 AArch64 profile 不申请它们；如扩展 AArch32 应另外补齐。

## RVV（三种 VLEN 均必需）

源码为 `impl/qs8-rsum.Bopt-rvv.c`；需要 `qcp_p_<去掉 __riscv_ 的名字>`。容量由 SEW/LMUL 和 VLEN 决定，不硬编码 32。下表单列简写名，均有 `__riscv_` 前缀。

| intrinsic | 行号 | 建议语义 |
| --- | --- | --- |
| vwadd_wv_i16m4_tu | 34,41,64,70 | 活跃 lane 为 signed16 旧和加 sign-extended signed8 输入，低16位；非活跃 lane 保留 passthrough。当前两份输入 vacc16 相同，按裁定13支持原地累加别名形式；不能替换成已有的非 `_tu` 合同 |
| vget_v_i32m8_i32m4 | 83,84 | 索引0/1分别提取连续低/高半部，保持 lane 位模式 |
| vget_v_i32m4_i32m2 | 89,90 | 同上，m4→m2 |
| vget_v_i32m2_i32m1 | 95,96 | 同上，m2→m1 |
| vadd_vv_i32m4 | 85 | 活跃 lane 的逐 lane 低32位加法，非活跃 lane 按默认 tail policy 建模 |
| vadd_vv_i32m2 | 91 | 同上，m2 |
| vadd_vv_i32m1 | 97 | 同上，m1 |
| vmv_v_x_i32m1 | 100 | 活跃 lane 为标量低32位；非活跃 lane 按默认 tail policy 建模 |
| vredsum_vs_i32m1_i32m1 | 101 | 结果 lane0 为 seed lane0 与 vl 个输入 lane 的低32位求和；其余 lane 按 ISA 归约尾部规则建模；合同中明确 vl=0 分支 |
| vmv_x_s_i32m1_i32 | 104 | 提取 lane0 并返回 signed32 标量 |

本 kernel 中所有普通 add/move 的 vl 为对应 VLMAX；最终 reduction 的 vl 也为 m1 VLMAX。建议库合同仍保留通用 vl 域。

## 已有部分与复核

库已有 vle8_v_i8m2、vmv_v_x_i16m4、vmv_v_x_i32m8、vwadd_wv_i32m8 和所用 vsetvl/vsetvlmax；没有把“原名不是声明名”误算为缺项。审计同时查原名、qcp_p_、qcpo_ 和 qcp_ 名称，在三个 rvv_contracts_vlen*.h 逐一核查。另对全库 .h/.v 搜索缺项关键名字，未找到可替代合同。

运行 `python3 audit_intrinsics.py`，覆盖不足预期返回 3；结果在 `audit/intrinsics.json`，含头文件哈希、源码哈希、所有必需项及调用行号。待补库后更新固定版本与模型映射，再继续 QEMU、lowering 和证明。
