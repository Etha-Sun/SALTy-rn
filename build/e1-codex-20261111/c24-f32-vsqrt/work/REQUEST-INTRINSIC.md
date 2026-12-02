> 已解决（2026-11-29）：MSG-LIB174 发布的 v1.7.4 已提供该项；以下保留原始补库请求供溯源。

# 统一库补项请求：RVV f32m8 sqrt

c24 / f32-vsqrt，2026-11-29。指定库 intrinsics-v1.7.3；未自行定义或修改 intrinsic 合同。

缺失 intrinsic：`__riscv_vfsqrt_v_f32m8(vfloat32m8_t op, size_t vl)`。
使用位置：`impl/f32-vsqrt.Bopt-rvv.c` 第 46、59 行，分别在流水循环计算当前块及末块 drain。

核查证据：`rvv/rvv_ops.json` 与 `rvv/rvv_contracts_vlen128.h`、`rvv_contracts_vlen256.h`、`rvv_contracts_vlen512.h` 中均无大小写无关的 sqrt 匹配。NEON 已有 `qcpo_vsqrtq_f32`，其模型为 `n_vsqrtq_f32`。

建议语义（请求，由统一库维护者裁定并实现）：为 VLEN 128/256/512 的 e32m8 增加指针化 ABI 与注册表项，对前 vl 个 binary32 位型逐 lane 施加 RVV sqrt 语义，默认 RNE 并规范化 NaN，保留有符号零；负非零输入与 -Inf 产生规范 quiet NaN，+Inf 不变，正数含 subnormal 正确舍入。不改变输入向量；输出非活跃 tail 依库现有 tail-agnostic 约定，不作为已定义结果使用。有效 vl 范围按库现行约定，覆盖本 kernel 的 1..VLMAX。不得直接复用 NEON 的 NaN payload 语义。

请同步提供函数式 Coq 模型、长度/活跃前缀引理、统一合同、lowering 映射及真实 intrinsic 的差分验证，更新版本清单与 SHA256。若工具用通用映射即可覆盖，仅需核实，无需新规则。

依 BRIEF 引用的 E1-BATCH-NSV 第 3.4 节，在该缺项补齐前停止本轮，不用旧包合同替代。
