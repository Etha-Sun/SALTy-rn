# v1.7.4 更新：原请求已全部补齐

2026-11-29：已核验三个 VLEN 的对应 provider，当前没有新增库缺项。以下是 v1.7.3 请求的历史内容。

# c29：统一库补项请求

目标库：`build/e2e3-workers-20261106/intrinsics-v1.7.3/`，MANIFEST 和三个 VLEN 合同头的 SHA256 已钉在 `pkg/ledger.json`。逐个精确名称检查见 `library-audit.json`；以下三个名称在 VLEN128/256/512 合同头及 rvv_ops.json 中均不存在。

| 原 intrinsic | 需要的 pointer ABI | Bopt 使用位置 |
| --- | --- | --- |
| `__riscv_vmax_vx_i8m8` | `qcp_p_vmax_vx_i8m8` | 流水循环和 final drain 的下界钳位 |
| `__riscv_vmin_vx_i8m8` | `qcp_p_vmin_vx_i8m8` | 流水循环和 final drain 的上界钳位 |
| `__riscv_vse8_v_i8m8` | `qcp_p_vse8_v_i8m8` | 流水循环和 final drain 的 signed-byte 写回 |

建议语义（仅请求，未在本包定义合同）：令 N=VLEN（SEW8、LMUL8 下的 lane 数，分别128/256/512），0≤vl≤N。沿用库的 UCharArray 向量表示，每个有效 lane 先按 signed int8 解释，再与 signed int8 标量执行 max/min，结果编码成 unsigned byte；无 `_tu` 后缀，尾部 lane 使用库中 tail-agnostic 的存在量化列表，不能假定保持。两运算只读输入向量并写独立输出向量。store 保留向量，把前 vl lane 经现有 `rv_vse_s8_list` 写入 CharArray 目标，范围外不写。

已有 `qcp_p_vle8_v_i8m8`、`__riscv_vsetvl_e8m8`、`qcp_p_copy_vint8m8_t`；已有 vv/tu max/min 和 u8m8 store 不能替代缺失 ABI。请共享库负责人补齐三个 VLEN 的合同、Coq 功能语义及其差分证据，再交本 worker 继续。

依 BRIEF 所引用 E1-BATCH-NSV §3.4 和 E1-COMMON“统一 intrinsic 合同库”要求，在原版差分完成后停止本轮；不自行定义、改写 intrinsic 合同，不修改 A/Bopt。
