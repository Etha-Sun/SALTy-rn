# c21：申请统一库补充 RVV m8 向量乘法

当前状态：RESOLVED_BY_V174（原申请时为 BLOCKED_MISSING_INTRINSIC），2026-11-29。
指定库：build/e2e3-workers-20261106/intrinsics-v1.7.3（只读）。

## 缺项及使用位置

- 原 intrinsic：`__riscv_vfmul_vv_f32m8`。
- 使用：`impl/f32-vmul.Bopt-rvv.c` 的 while 循环中，va 与 vb 相乘得到 vacc。
- 所需 pointer-form 名称：`qcp_p_vfmul_vv_f32m8`。
- 建议签名：`void qcp_p_vfmul_vv_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)`。

## 建议语义（供库维护者审查，非本包自定义合同）

沿用同库 m1/m2/m4 的 vv 乘法合同模式及 `rv_vfmul_vv_list`：活动 lane 执行现有 RVV binary32 乘法模型，尾部 lane 按库的 agnostic 尾列表处理。完整输入寄存器保留，输出寄存器按相同别名约束持有对应 UIntArray。VLEN 128/256/512 分别有 32/64/128 个 cell，vl 边界与已有合同一致。不得以 vf 形式或改变 LMUL 代替原程序。

## 核查证据

- rvv/rvv_ops.json 没有 qcp_p_vfmul_vv_f32m8。
- rvv/rvv_contracts_vlen{128,256,512}.h 都没有该声明。
- 三个头文件都有 qcp_p_vfmul_vv_f32m4 和 qcp_p_vfmul_vf_f32m8，确认不是遗漏搜索 vv/vf 名称差别。
- RvvModel.v:140 已定义 rv_vfmul_vv_list；RvvNan.v:120 已有 fp32_mul_nan_eqv。
- Bopt 所需加载、存储、vsetvl 的 m8 合同均存在。
- 机器可读复核和 SHA256 见 intrinsic-audit.json。

请监督者补入统一库的三种合同及相应 inventory、生成器和差分/交叉核查资产，并指定可使用的版本。遵照 E1-COMMON 的“库里缺的 intrinsic……然后停下”及 E1-BATCH-NSV 第 3.4 节，本轮没有自行补合同，也没有把申请语义用于证明。

## 已解决
MSG-LIB174 发布 v1.7.4；三种 VLEN 的 qcp_p_vfmul_vv_f32m8 均已补齐。本申请保留为历史，不再阻塞。
