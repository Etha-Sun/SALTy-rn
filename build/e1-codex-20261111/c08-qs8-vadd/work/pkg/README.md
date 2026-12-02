# qs8-vadd-minmax：原版反例与修复变体证明包

原始 NEON 与最终 Bopt RVV 不等价。真实 XNNPACK init 可产生的反例：输入及输入零点均 0，scale_a=scale_b=2^-10，scale_out=1，输出零点 4，batch=1；NEON 输出 4、原 Bopt 输出 0。冻结原件保存在 impl/，来源与哈希在 ledger.json。

[VEKTO-V-候选] Bopt_fixed 以 variants/ 中的最小补丁生成：输出零点改为在 32→16 饱和窄化后饱和加入，保留其余优化结构。原版反例为主结果；候选变体等待监督者预审登记，性能未测。

```bash
python3 proof/check.py --jobs 32 --run-dir <空目录>
```

完整运行预期 rc=0、partial=false。只接受本次完整运行 status.json 的最终结果；依赖历史记录、仅生成 VC 或选取部分义务都不能通过。包可以单独复制到另一个目录运行；冻结源码、补丁、合同、证明均从包内读取，共享的固定工具链、XNNPACK 及统一 intrinsic 库从 ledger 指定的仓库环境读取。

门禁重新生成 lowering，执行真实生成的 copy 辅助体和未改写的 XNNPACK init，重跑原版反例、修复回归及实际调用 intrinsic 的 QEMU/模型差分测试；fresh 编译数学桥接与非空性见证，重新生成和证明完整 C 单元（NEON 389、RVV 每种 VLEN 60、比较器每种 VLEN 11 个实际 VC），组合为 VC_Correct，并审计实际 Print Assumptions。合同逐字比较、每种 VLEN 12 个变异负例、部分运行非零负例均在门禁内。

证明采用统一库 v1.6，仅覆盖 VLEN 128/256/512，little-endian、64 位指针、RVV vstart=0；输入各有 batch+7 字节可读范围，输出各有 batch 字节，相关内存资源分离 [VEKTO-C-018]。精确参数范围与观察函数见 spec.c / contracts/。观察输出字节和输入/参数保持，不观察 QC/vxsat 等状态。数值桥接定理闭合；C 证明只依赖 STANDARD 白名单。源到模型/lowering、编译器和 QEMU 是明确的信任边界，不声称编译器或指令集正确性。原版 int64→int32 转换按所固定 Clang 目标行为解释。完整条件、复用、重试及结论见工作目录交付报告。
