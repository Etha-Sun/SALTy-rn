# 模型到完整 C 正文的证明依赖

统一 intrinsic 合同仅来自 ledger 钉住的 intrinsics-v1.2。原版/修复 RVV 与 NEON X-C 由批准 v1.15 工具生成；注释生成器独立检查普通 C token 相等。旧 IntegerFold/NibbleModel 重新编译。

IntegerBridge 连接 byte 解释、模32位 MAC、ASR4/SCVTF；Float/Fma/Compare/Clamp/Pipeline 桥覆盖全部 binary32，以及 NEON 合同允许的乘法/FMA 操作数交换。内部 finite 分类只是证明分类，不限制公开输入域。

PackedModel/KernelMemory/Input 连接 NR16 panel、可读输入范围与实际分离逻辑资源；PrefetchSchedule/KernelUpdate 处理 RVV 双缓冲预取。KernelNeonStep/Unroll 连接原 NEON 8/6/4/2 次 MAC 展开。KernelNeonObserve/TailObserve 处理四组向量与全部 1–15 列尾部。StridedOutput 用顺序 overlay 描述允许重叠的输出。

model_check.py 按依赖检查 48 个模块。neon_vc.py 与 rvv_vc.py 分别生成每个实际 C 义务的独立 Coq 证明并审计 STANDARD，完整时编译实现 VC_Correct 的 BodyChecked 模块；调用者使用同一公开合同，final_gate.py 比较合同、清点完整库存并导入四个正文和调用者的最终模块。数组资源匹配的 11 条策略均有 StrategyCheck 和 Coq 证明，不扩大可信基。

native_model.py 从实际原生测试字节解码完整 panel，用 Coq 参考模型验证 396 组物理输出；copy_run.py include 并执行实际生成的 copy 头；helpers_vc.py 同时证明和执行原 math.h 函数体。局部 clamp 脚本保留作历史诊断，最终检查以完整正文闭包为准。
