# c19 f32-vadd 执行计划（2026-11-29）

## 目标与差异
冻结 impl/f32-vadd.A-neon.c 与 impl/f32-vadd.Bopt-rvv.c，证明 A 与最终 Bopt 在 VLEN128/256/512 下的整核 C 层等价性。A 每轮四个 float，尾部仍读取四个 cell，只存有效元素；Bopt 用 e32m4，先预载，循环预载下一组、计算和存出当前组，最后排空。不能沿用旧 B0 定理。

共同前提：正 batch 且为 4 的倍数；两个输入各有 round_up(n,4) 个可读 float；输出有 n 个可写 float；按 [VEKTO-C-018] 输入与输出不重叠。地址界限显式记录。舍入模式 RNE；编译记录 -ffp-contract=off。按当前 NaN 裁定，先检查原版逐位差分，NaN 差异保留为主结果，条件采用 C-017b（计算中不出现 NaN），不修源码。正负零和无穷边界不能擅自排除。

## 可能的反例
NEON 保留 NaN payload，RVV 运算 canonical NaN，可能产生逐位差异，包括 Inf + -Inf。流水线轮转和最后不足 VLMAX 的一组需覆盖；可读范围仅做代码分析，不做触发内存访问异常的实验。

## 复用清单
1. intrinsics-v1.7.3：neon_contracts.h/NeonLib.v、rvv_contracts_vlen{128,256,512}.h、RvvArray/RvvModel/RvvNan，以及统一策略。钉住 MANIFEST-v173.json 和所有实际依赖哈希。
2. 旧 verified/f32-vadd：数学模型、比较与组合证明、NEON 循环和尾部的证明思路；旧 intrinsic 合同禁用。旧观察关系忽略 NaN payload 和零符号，不能未经审阅继承。
3. c14 的结构、合同门禁和完整调用闭合、witness；二元运算的规格和双缓冲循环需重新适配。不得继承它的绝对路径和旧库版本。
4. tools/rvv_ptr_lower 整体 vendor 到 pkg/tools-vendor，所有语义保持改写仅用该副本，记录哈希。

## intrinsic 覆盖
已确认 RVV vsetvl_e32m4、qcp_p_vle32_v_f32m4、qcp_p_vfadd_vv_f32m4、qcp_p_vse32_v_f32m4、qcp_p_copy_vfloat32m4_t；NEON load/add/store/get_low/get_high/lane_store 均有合同。具体 lowering 后再次检查调用闭合。当前未发现缺项。

## 执行与成本
写计划后继续：原版 QEMU 差分 → 原版 lowering → 建立共同模型及双缓冲不变量 → QCP/Coq 逐阶段检查 → 空目录最终 --jobs 32 → 搬移复检。开发 --jobs 8，QCP 64 GiB、coqc 32 GiB，均有限 timeout；资源用 Python resource。预计数小时以内，复用应节省规格结构与大部分内存引理；比例仅作工作估计，不声称受控测量。单次超过两小时的命令交监督者。

## 停止条件
严格限于本批第 3 节：人工兼容改写签字、库缺 intrinsic、工具缺规则、需要源码修复、无 XNNPACK 依据的新条件、单次运行超过两小时。不得提交 git，所有写入限制在本 work 内。
