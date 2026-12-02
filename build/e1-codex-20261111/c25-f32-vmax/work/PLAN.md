# c25 f32-vmax 执行计划（2026-11-29）

已完整读取 BRIEF、E1-COMMON 及优先级更高的 E1-BATCH-NSV。写完继续第二阶段。

A 是原始 NEON 四 lane 主循环及显式 2/1 lane 尾部，末次载入需 n+3 可读范围；Bopt 用 LMUL=8 的 VLMAX 主循环及可变 VL 尾部。VLEN128/256/512 对应 VLMAX32/64/128。A 的 FMAX 传播 NaN，Bopt 的 vfmax 返回单侧非 NaN 操作数，因此预期 qNaN 与 1.0 形成 DIV-001 反例。零符号、Inf、非规格数仍需覆盖。

主结果保留原版不等价，按 P-NaN 和 C-017 继续证明输入无 NaN 时的条件结果，不修复任何 kernel。采用 C-018 输出与输入分离；padding 只作为可读范围前提，以代码分析确定，不做触发崩溃实验。

复用：统一 intrinsics-v1.7.3 的 NEON/RVV 合同、类型、Coq 模型和数组策略（需钉住 MANIFEST-v173.json 和文件哈希）；旧 f32-vmax 的 Model.v/位模型仅作数学参考，不复用其修复 RVV 或 intrinsic 合同；final-minmax-reproduction 的原版 C/QEMU harness；c14 的 additions-only 注释生成器、布局和门禁结构（移除其旧绝对路径和历史资源配置）；共享库跨 ISA min/max 引理优先查找复用。

初查所需 NEON vld1q_f32/vmaxq_f32/vst1q_f32/vget_low_f32/vget_high_f32/vst1_f32/vst1_lane_f32 及 RVV vsetvlmax_e32m8/vsetvl_e32m8/vle32_v_f32m8/vfmax_vv_f32m8/vse32_v_f32m8 均存在；工具生成 copy 辅助按共享库合同处理。第二阶段还需核对 lowering 实际输出的完整调用闭包。

先执行原版 QEMU 差分和 L1 可达性分析，再生成两侧 pointer-form，证明 lane/list 桥与所有整核 VC，组装搬移门禁。预计需要数小时；单条超过两小时的运行交监督者，不以总体工作量停下。开发 --jobs 8，最终 --jobs 32；QCP 64 GiB、coqc 32 GiB 外层有限时限。只在批次第 3 节列出的停止条件下停止；历史记录不当作新验证结果。
