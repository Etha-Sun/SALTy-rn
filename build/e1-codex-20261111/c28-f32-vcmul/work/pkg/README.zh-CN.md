# E1 f32-vcmul：原件、条件规格与可重放证明

目标是固定的原始 NEON A（SALTy-rn be16280c7）和最终 RVV Bopt（optimized-rvv-kernels 80feb4564）。冻结源码及上游 harness 在 impl/，不使用工作树 kernels/target。两侧没有语义修复或人工兼容补丁；QCP 单元由包内 tools-vendor/rvv_ptr_lower 确定性生成，随后只加入证明注释。

公开规格在 spec.c、spec/compare.c 和 proof/coq/Model.v。batch=4*n，n>0，输入是 real[n]、imag[n]，随后有三个已定义、可读的 padding float。两个输入和两组输出由分离资源描述，采用既定 [VEKTO-C-018]；不覆盖原地调用。params 不被解引用，不增加字段值或非空前提。数组资源的地址有效性用于证明 uintptr_t 加法不回绕，没有另加地址上界假设。

条件 [VEKTO-C-017b] 具体是：每个活跃 lane 的 ar/ai/br/bi、四个舍入后的乘积、最终实部差与虚部和均无 NaN。padding 的值不受这个条件限制。实部为两次舍入的 ar*br-ai*bi，虚部为 ar*bi+ai*br。postcondition 将每一部分固定为同一个确定的 cm_piece 列表，因此包含零符号的精确对应；公开 C 比较器另使用数值相等或双方 NaN 的观察关系。未证明无条件的 NaN 感知等价性。

原版在严格位相等下存在 NaN payload 差异。门禁重新编译并在 QEMU 复现该差异，保留为主结果；不修改代码。每种 VLEN 的原版有限回归包含128组输入、16248个输出lane，2079处位差异均为双方NaN。比如 ar=80000001、ai=3f800000、br=3f800000、bi=7f800001 时，A 实部为7fc00001、Bopt为7fc00000。这个例子不反驳“双方NaN视为相同”的观察关系，也不自动构成 XNNPACK operator bug。

固定配置为 RV64/AArch64、LP64、little endian、binary32/RNE、gradual underflow，NEON FPCR=0、RVV frm=RNE/vstart=0。RVV e32m2 分别验证 VLEN128/256/512，即 VLMAX8/16/32；vf 是满足 vsl_ok 的全称参数，没有固定为 min(AVL,VLMAX)。编译要求 -O2 -ffp-contract=off -fno-fast-math，由门禁检查实际命令行。

运行需要已有的 QCP2.1.4、Coq8.20.1、Zig、QEMU，以及只读统一库 intrinsics-v1.7.4。ledger.json 钉住 MANIFEST-v174.json、SHA256SUMS-v174、实际外部工具与本包文件。库里的 intrinsic 合同原样使用，不在本包重定义。

```sh
python3 proof/check.py --repo <configured-repository-root> --jobs 32 --run-dir <empty-directory-outside-pkg>
```

位于已配置仓库下时可省略 --repo，也可设置 VEKTO_REPO。开发阶段使用 --stage prepare --jobs 8，正常完成返回3；只有完整门禁全部通过才返回0，且 status.json 的 passed=true、partial=false、whole_kernel_verified=true。失败或中断不能视为证通。每次运行必须使用空目录，生成物不写入 pkg。

门禁重生成两侧及三种配置的 C/VC，从源编译本案模型、策略和全部 body/comparator/caller 义务，以 VC_Correct 检查覆盖并逐项审计 Print Assumptions。另做 B1 扫描、合同逐字比较及 Require/Ensure 变异拒绝、调用闭包检查、注释前后 C token 比较；在两版 QEMU、三种 VLEN 和不同 tail 策略的22个场景中执行原版和工具生成体，运行独立标量 oracle、真实比较器及错误输出负控。差分测试是有限证据，不能代替形式证明。

保证范围是统一 intrinsic 语义下的 C 层部分正确性。编译器、真实 ISA 到合同的可靠性、实际向量和形式数组表示的对应依赖已审阅的模型边界；没有宣称终止性、任意硬件 VLEN、FP flags/traps 或性能收益。允许的 Coq/QCP 内存、地址与数学假设保留在运行目录的 Assumptions 日志中。历史成功记录不参与本次判断。
