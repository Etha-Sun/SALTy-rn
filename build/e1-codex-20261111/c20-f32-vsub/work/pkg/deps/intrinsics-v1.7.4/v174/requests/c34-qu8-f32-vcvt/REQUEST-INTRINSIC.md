# c34 统一 RVV 库缺项申请

2026-11-29。目标库 intrinsics-v1.7.3。三个 VLEN 合同头均缺以下函数；检查已包含规则工具的 `__riscv_*` → `qcp_p_*` 命名映射，非仅搜索原名。证据见 `intrinsic-audit.json`。

| 原 intrinsic | Bopt 调用位置 | 请求的指针合同名 | 建议语义（待库维护者审核） |
| --- | --- | --- | --- |
| `__riscv_vwsubu_vx_u16m4` | 双块和尾部减零点 | `qcp_p_vwsubu_vx_u16m4` | 活跃 lane 为 `(unsigned8(x)-unsigned8(zp)) mod 65536`；先零扩展再做 16 位减法，不能按 8 位减法回绕。 |
| `__riscv_vreinterpret_v_u16m4_i16m4` | 上述减法结果后 | `qcp_p_vreinterpret_v_u16m4_i16m4` | 保持 16 位 cell 比特模式；signed 解释由消费方模型完成。 |
| `__riscv_vfwcvt_f_x_v_f32m8` | reinterpret 后、浮点乘 scale 前 | `qcp_p_vfwcvt_f_x_v_f32m8` | 将输入 cell 解释为 signed16，精确转换到 binary32 位模式，遵守库的 RNE 环境。 |

三者均需 VLEN 128/256/512；相同活跃 lane 上界为 VLEN/4（32/64/128）。沿用库的无符号 cell 表示、tail-agnostic、输入保持、输出独立内存要求；reinterpret 是否保留完整尾部由库统一裁定，不在本包定义。

请同时提供具名 Coq 语义、合同导出/类型覆盖、真实 intrinsic 对模型差分及库清单哈希更新。没有新增本地 intrinsic 合同或替代函数；未改 A/Bopt。

按 E1-BATCH-NSV 第 3.4 节和 E1-COMMON 的统一库要求，本轮在此停止。补库后按 PLAN 继续原版 QEMU 差分和整核证明。
