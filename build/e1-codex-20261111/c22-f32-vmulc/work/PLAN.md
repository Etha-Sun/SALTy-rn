# c22 f32-vmulc 执行计划（2026-11-29）

已完整读取 BRIEF、E1-COMMON 所有追加章节和 E1-BATCH-NSV；冲突以新服务器补充为准。分支 vekto，仓库有大量其它 worker 的未提交工作，仅写本 work，不提交。

## A / Bopt 和风险
A 为 be16280c7 的 NEON 广播乘法，先读一个 input_b，4 元素循环，尾部读完整 4 元素后按 2/1 元素存储。Bopt 为 80feb4564 的 RVV，先读一个 input_b，e32m8 的 VLMAX 循环，末尾 vsetvl(n)。VLEN128/256/512 分别有 32/64/128 个 lane，尾部 AVL 小于 VLMAX，因此 vl=n。
没有归约或 FMA 顺序差异；NaN 位传播、0*Inf 可能导致比特差异，先跑原版 QEMU。默认观察为数值相等或同为 NaN，记录比特差异。C-018 排除输入/输出重叠。A 需要最多 3 个额外可读 float，仅做静态可读范围分析，不做触发内存异常的实验。RNE、NEON FZ=0、RVV frm=RNE，编译 -fno-fast-math -ffp-contract=off。

## 复用
统一库 intrinsics-v1.7.3 是唯一 intrinsic 合同来源，钉住 MANIFEST-v173.json、SHA256SUMS 和实际依赖。已查 NEON dup/load/mul/get_low/get_high/store/lane-store 和 RVV vsetvlmax/vsetvl/load/mul/store，全数存在，当前无缺项。
旧 verified/f32-vmulc 的 vmulc_values、NeonResult/RvvResult 作为数学结构参考；旧 fp32_mul 与真实 NaN 位语义不同且旧合同禁用，不能直接继承结论。c14 的 check.py、gen_*_unit.py、策略/门禁、difftest 结构可复用，需移除绝对路径和 time 依赖，更新 v1.7.3 及新源码。
完整复制当前 rvv_ptr_lower 到 pkg/tools-vendor，不能修改工具实现；配置在运行目录按显式环境根定位。源码冻结在 pkg/impl，所有 lowering 由工具生成，注释注入必须核对 C token 不变。

## 执行顺序和估计
1. 原版 A/Bopt QEMU 差分，包含边界长度、特殊浮点、随机位和 NaN；若反例，按 L1 查真实路径。
2. 工具 lowering，统一库接口核对；组装按 lane 乘法及前后缀内存不变量证明，三个 VLEN 共用参数化数学引理。
3. 合同完整比较及变异、B1、调用闭包、Assumptions 白名单、非空见证、intrinsic difftest 重跑。
4. 开发 --jobs 8；最终空目录 --jobs 32，复制 pkg 到另一位置完整复跑。QCP 64 GiB/coqc 32 GiB，各有外层有限 timeout，资源用 Python resource 记录。
预计差分/生成 <30 分钟，证明迁移及门禁数小时（未经实测的估计，不构成停止理由）。若单次完整运行需 >2h 则交监督者。其它停止条件严格遵循新批次第3节。
