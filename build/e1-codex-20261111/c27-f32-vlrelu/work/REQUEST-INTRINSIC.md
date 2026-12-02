> 2026-11-29 后续：MSG-LIB174 已发布 v1.7.4，以下两个缺项均已补齐并核对；本请求现已解决，原文保留为历史。新库身份见 pkg/ledger.json。

# c27：统一库缺项（2026-11-29）

指定库：`build/e2e3-workers-20261106/intrinsics-v1.7.3/`（只读）。MANIFEST-v173.json SHA256：`aaec895034abbae96dab3a4edc7fddcbf5a40987087d2ccc7143f0e6cb6bc276`。

对 rvv_contracts_vlen128.h、256.h、512.h 检索原名及 qcp_p_ 指针名，以下两项全部不存在；另对 rvv 下全部 .h/.v 检索，也无同名项。机器可读审计与文件哈希见 `intrinsic-audit.json`。

| 缺失 intrinsic | 冻结 Bopt 行号 | 建议补库语义（待库维护者核定） |
| --- | --- | --- |
| `__riscv_vmslt_vx_i32m8_b4` | 30、39、48、59、68 | active lane 对 32 位有符号整数作严格小于 scalar 比较，mask cell 为 0/1；本题 scalar=0，用于符号位测试。尾部遵守库的 mask agnostic 约定。 |
| `__riscv_vfmul_vf_f32m8_mu` | 31、40、49、60、69 | active 且 mask=1 的 lane 做 RVV f32 乘法；mask=0 的 active lane 精确保留 maskedoff 输入。本题 maskedoff 与乘数 vx 是同一寄存器，指针合同必须支持两个只读参数相同，不能要求分离所有输入。尾部按 _mu 的 tail-agnostic 约定，不把 tail-undisturbed 当作承诺。 |

请同时提供三种 VLEN 的指针合同、统一 Coq 模型/引理、必要工具映射与逐比特差分证据。浮点乘法使用统一库忠实 RVV 语义及既定舍入前提，不使用旧 QCP fp32_mul 的 NaN 位模式。

本文件只建议语义，不是新合同。未修改库、A/Bopt 或规则工具；未引入公理。依据 E1-BATCH-NSV 第 3.4 节及 E1-COMMON 的缺 intrinsic 规则，本轮到此停止，等待监督者补库。
