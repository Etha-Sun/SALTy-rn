# c21 f32-vmul 复用评估与执行计划

2026-11-29。本轮遵循 BRIEF、E1-COMMON 全部补充及优先级更高的 E1-BATCH-NSV。
当前分支 vekto；仓库有大量他人改动，仅写本 work，不提交。

## A 与 Bopt

冻结原版来自 impl/，未读取 kernels/target。A 每轮处理 4 个 float，尾部仍加载 4 个 lane，按 2/1 lane 写出；Bopt 使用 e32m8 动态 vl 循环，逐 lane 相乘。VLEN 128/256/512 对应 VLMAX 32/64/128。两侧没有求和或 FMA 重排。
Bopt 对两个输入及输出使用 restrict；输入与输出分离采用 [VEKTO-C-018]。两个只读输入是否允许互相重合须在最终合同中准确表达，不把更强的全缓冲区互不重叠要求静默继承自旧包。
输入长度是正的 4 字节倍数。A 尾部要求额外可读范围（最多 3 个 float）；仅作静态分析，并使用统一库 mixed_full 表达未定义 padding，不要求 padding 已初始化。

## 可能的差异与观察

普通 lane 的操作次序相同，预期可复用逐元素乘法模型，尚未证明。
NaN payload、符号及 0*Inf 生成的 NaN 可能造成比特差异；需原版 QEMU 差分区分精确位比较与旧 spec 的“数值相等或双方 NaN”观察，不能把旧包结论当成本轮结论。不得静默换观察关系或收窄输入。
如需 NaN 条件，按本批既定 C-017/C-017b 政策登记，不修代码。
浮点环境预计明确 RN/RNE、非 flush-to-zero，以及不启用 fast-math；编译前提由最终门禁检查。

## 复用清单

- 统一库 intrinsics-v1.7.3：neon_contracts.h、NeonLib.v、neon_array 策略，RVV 的 RvvModel/RvvNan/RvvArray 与三种 VLEN 合同。库中已有 rv_vfmul_vv_list、fp32_mul_nan_eqv，可复用语义和桥接引理。
- 旧 verified/f32-vmul：spec.c 的功能模型及 NanBridge、QcpVadd、VaddComparator、VaddWrapper、relations 中有关乘法及数组分段的引理。旧文件虽名为 vadd，运算实际为 fp32_mul。不得复用旧 intrinsic 合同或历史验证结论；原有 cap=32 的 RVV 证明不能覆盖三个新 profile。
- c14-f32-vrndne/work/pkg：check.py/contract_gate.py 的门禁结构、spec 比较器、NEON/RVV 数组与内存证明。不能原封照搬其绝对路径、旧库版本、外置工具依赖和资源限制。
- 当前 tools/rvv_ptr_lower 整体复制至未来 pkg/tools-vendor，并钉住全部文件哈希；只调用包内副本。

## intrinsic 覆盖核查及停止条件

A 的 vld1q_f32、vmulq_f32、vst1q_f32、vget_low_f32、vget_high_f32、vst1_f32、vst1_lane_f32 均有 pointer-form 合同。
Bopt 的 vsetvl_e32m8、vle32_v_f32m8、vse32_v_f32m8 均有合同。
**缺少 __riscv_vfmul_vv_f32m8 的 qcp_p_vfmul_vv_f32m8 合同**：三种头文件以及 rvv_ops.json 都没有，已有 m8 vf 乘法和 m4 vv 乘法不能替代。
按共同要求和本批第 3.4 节，写 REQUEST-INTRINSIC.md 后停止，禁止包内自定义合同。该缺项不是证明失败。

## 补库后步骤与估计

1. 接收监督者指定的新库版本和 manifest，重新核对合同覆盖及工具配置。
2. 原版 C/QEMU 差分覆盖短尾、VLMAX 附近及多轮长度、随机位模式、零/次正规/无穷/NaN；不做内存范围动态实验。
3. 规则工具生成两侧 pointer-form 单元，复用已有数学引理，重建与新合同匹配的 VC。
4. 组装可搬移 pkg：合同逐字比较和变异检查、call closure、B1、Print Assumptions 白名单、difftest 重跑、partial 非零退出、命令及资源记录。
5. 开发 --jobs 8；QCP 64 GiB、coqc 32 GiB，均有限进程 timeout，无战术级 timeout；资源用 Python resource 或 /proc，不硬依赖 /usr/bin/time。
6. 空目录 --jobs 32 完整门禁，并复制 pkg 到另一条路径再完整复检。

工作量估计：补库后约半天至一天，取决于新合同下的数组 VC；不是实测成本。预计主要复用数学和门禁结构，无法可靠量化节省比例。任何预计超过 2 小时的单次命令交监督者运行。当前尚未启动差分、lowering、QCP 或 Coq 任务。

## 2026-11-29 恢复执行
MSG-LIB174 指定改用 intrinsics-v1.7.4。m8 vv 合同已补齐；保留原缺项记录作为历史。新增复用来源 c19 新服务器已完成包；其 NEON 二元算子循环/尾部与本题同形，算术改为乘法，RVV 单循环另建不变量。spec 维持历史已定义 n+3 padding 的范围（不声称 mixed_full 扩展已实现）。
