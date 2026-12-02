> 历史请求：MSG-LIB174 通知后已核对 v1.7.4，以下 8 项全部补齐，当前不再因本请求停止。

# qu8-rsum：统一库补项请求

2026-11-29。适用 intrinsics-v1.7.3；MANIFEST-v173.json SHA256：aaec895034abbae96dab3a4edc7fddcbf5a40987087d2ccc7143f0e6cb6bc276。
检查 neon/neon_contracts.h 与 rvv/rvv_contracts_vlen{128,256,512}.h，并在 neon/rvv 的 .v/.h 中搜索原名，以下合同均不存在；完整已具备/缺项清单见 intrinsic-inventory.json。
以下仅为语义建议，不是包内合同，也不是已批准模型。

| intrinsic | 冻结源码位置 | 建议语义 |
|---|---|---|
| vpadalq_u8 | A:32,42,48 | 8 个 uint16 lane：R[j]=(A[j]+B[2j]+B[2j+1]) mod 2^16；输入寄存器保持 |
| vpadalq_u16 | A:34,50 | 4 个 uint32 lane：R[j]=(A[j]+B[2j]+B[2j+1]) mod 2^32 |
| vmulq_u8 | A:47 | 16 个 uint8 lane：R[j]=A[j]*B[j] mod 256 |
| vaddvq_u32 | A:53，XNN_ARCH_ARM64=1 | 4 lane 总和 mod 2^32，返回 uint32，输入保持 |
| __riscv_vwaddu_wv_u16m4 | Bopt:50–67,93,100 | 活跃 lane j：R[j]=(A16[j]+B8[j]) mod 2^16；尾部 agnostic。原调用为目标与第一个源相同，需支持原地形式，避免要求分离同一个寄存器资源 |
| __riscv_vwaddu_vx_u16m4 | Bopt:110 | 活跃 lane j：R[j]=zero_extend(B8[j])+zero_extend(uint8 scalar)，16 位结果；这里 scalar=0，尾部 agnostic |
| __riscv_vwredsumu_vs_u16m4_u32m1 | Bopt:70–73,101,111 | vl>0 时结果 lane 0=(seed32[0]+sum(A16[0:vl])) mod 2^32；其余 lane agnostic。原调用目标与 seed 相同，需支持原地形式 |
| __riscv_vmv_x_s_u32m1_u32 | Bopt:116 | 返回寄存器 lane 0 的 uint32 位值，源寄存器保持 |

RVV 三种 VLEN 都需要；e8m2/u16m4 lane 数分别为 32/64/128，u32m1 lane 数为 4/8/16。遵守统一库数组谓词及尾部存在量化约定。需配 Coq 语义、可靠性/长度引理和库侧差分证据，不只添加 C 声明。

按 E1-COMMON 和 E1-BATCH-NSV §3 明示要求，停止等待监督者补库。不修改统一库、不从旧包移植自定义 intrinsic 合同、不以标量替代原函数。
