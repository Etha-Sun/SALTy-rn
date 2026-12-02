# 偏离原始严格目标的总表（人工审核入口）

E1 的原始目标是：在旧公开合同的完整输入域上，原始 NEON A 与最终优化 RVV Bopt 的输出满足严格的观察关系。凡是在这个目标上做了让步，就在这里登记一条，并在对应包的 `spec.c` 中用统一标记写明。

**spec.c 中的标记格式**（普通 C 注释，不能用 `/*@`，因为 `/*@` 是 QCP 注释语法）：

```c
/* [VEKTO-C-001] 条件：输入不含 NaN
 *   依据：google/XNNPACK#441（维护者不保证 min/max 的 NaN 行为）
 *   精确边界：同一位置两个输入要么都是 NaN、要么都不是
 *   反例：research/bugs/divergences/DIV-001 */
```

标记紧贴它所修饰的 Require、Ensure 或观察关系定义。审核时执行 `grep -rn "VEKTO-" <包>/spec.c`，就能列出该包的全部让步。

## 编号规则

- **C-xxx 输入条件：** 在 `equivalent` 的 Require 中缩小输入域。
- **R-xxx 观察关系：** 放宽"相等"的含义，例如允许 ±1 误差、不比较 NaN payload。
- **V-xxx 程序变体：** 证明的对象不是原始程序，而是修复版（A_fixed、Bopt_fixed）。
- **G-xxx 全局前提：** 对所有 kernel 都成立的环境和建模前提。

每一条都要保留原始结论（反例），并单独计数。

## 全局前提

| 编号 | 内容 | 依据 |
|---|---|---|
| G-001 | 浮点环境：RVV `frm = RNE`；NEON 为 AArch64，`FPCR.RMode = RN`，`FZ = 0` | Linux/XNNPACK 默认设置 |
| G-002 | intrinsic 语义由人工审核的合同给出，没有对 ISA 做形式化对应证明；人工审核状态见各包的 ledger | INTRINSIC-SPEC-POLICY |
| G-003 | RVV 侧证明的是规则工具 `tools/rvv_ptr_lower` 改写后的程序；改写的正确性依据是规则表和差分测试 | 工具 README |
| G-004 | 部分正确性：不证明终止性；不证明编译器到机器码的对应 | — |
| R-000 | 浮点观察关系：两边都是 NaN 即视为相等，不比较 payload；±0 按数值相等处理。适用于所有采用旧包"数值相等"关系的 f32 kernel | XNNPACK 一元 tester 只断言 isnan（`test/vunary-microkernel-tester.h:122`）；C 语言不保证 NaN payload。二元 tester 对 NaN 没有断言 |

## 逐 kernel 登记

| 编号 | kernel | 类型 | 内容 | 依据 | 原始结论 | 状态 |
|---|---|---|---|---|---|---|
| V-001 | s8-vclamp | 程序变体 | A_fixed：NEON 尾部两处 min/max 顺序对调，与参考语义一致 | XNN-001；XNNPACK 参考语义 `min(max(x,lo),hi)` | 原始 A ≠ Bopt（XNN-001） | A_fixed ≡ Bopt 已证（W4），**监督者复检通过** |
| C-001 | f32-vmax | 输入条件 | 输入不含 NaN | google/XNNPACK#441 | A ≠ Bopt（DIV-001） | **条件配对通过**（W19），**监督者复检通过** |
| C-002 | f32-vmin | 输入条件 | 输入不含 NaN | google/XNNPACK#441 | A ≠ Bopt（DIV-002） | **条件配对通过**（W19，11:5x UTC），**监督者复检通过** |
| V-002 | f32-f16-vcvt | 程序变体 | Bopt_fixed：恢复 NaN 路径 | BOPT-002 | A ≠ Bopt | 修复与证明中（W17）；RTL 性能待测 |
| V-003 | qu8-vadd-minmax | 程序变体 | Bopt_fixed：改为饱和截窄 | BOPT-003 | A ≠ Bopt | 修复与证明中（W18）；RTL 性能待测 |
| R-001 | qs8-vmul-minmax-fp32 | 观察关系 | 输出允许 ±1 误差 | XNNPACK tester 容差 | A ≠ Bopt（DIV-003） | 证明中（W24） |
| C-003 | qu8-vadd-minmax | 输入条件 | params 限定为 XNNPACK `xnn_init_qu8_add_minmax_scalar_params` 在合法量化参数下实际能产生的取值（如 shift 13..30、乘数与 bias 的对应范围；W18 按 init 代码推出精确条件并引用代码行） | L1 第 1 步：XNNPACK 不会产生这个范围以外的参数；旧合同允许任意 int32 shift，在这些取值上 A 和 Bopt 都可能有 C 未定义行为 | 原始 A ≠ Bopt（BOPT-003） | 监督者按 L1 自主决定；与 V-003 一起由 W18 证明 |
| C-004 | qs8-rsum | 输入条件 | 与求和顺序无关的不溢出条件：`n ≤ 2^24`，`Init − 128·n ≥ INT32_MIN`，`Init + 127·n ≤ INT32_MAX`。11:15 第二次修订：kernel 先从 0 开始累加、最后才加 Init，所以从 0 开始的部分和也要在范围内；这正是 XNNPACK 标量参考本身无 UB 的输入域 | 溢出是 C 未定义行为，此类输入在 C 层面没有语义；XNNPACK 自己的标量参考实现在同样输入上也会溢出 | A 和 Bopt 在 Init=INT32_MAX 时都有 UB（W20 用 UBSan 实测） | **条件配对通过**（W20 R5，13:26 UTC，VLEN 512/128/256），**监督者复检通过**（vegeta 会话记录，11-05 下午）；证据包在 vegeta，未推送 |
| C-005 | qs8-rdsum | 输入条件 | 同 C-004（逐通道累加不溢出）；rows 转 int 的问题另按 L1 判断（可能是 XNN-002） | 同 C-004 | A 的标量尾部在 Init=INT32_MAX 时有 UB | 暂停：生成 NEON 侧 VC 时 QCP 崩溃（QCP-004），见"搁置" |
| V-004 | u8-vclamp | 程序变体 | A_fixed（XNN-001 的 u8 版）与 Bopt_fixed（params 改用 XNNPACK 的 uint32 布局） | XNN-001、BOPT-001 | 原始 A ≠ Bopt：顺序正常的上下界下 Bopt 也输出 0（W14 实测） | **A_fixed ⇔ Bopt_fixed 完整配对通过**（W14，11:03 UTC），**监督者复检通过**；Bopt_fixed 的 RTL 性能待测 |
| C-006 | x32transpose | 输入条件 | block 的宽、高都 ≥ 1 | L1 第 1 步：XNNPACK 对零维张量直接跳过 | A ≠ Bopt：宽 0、高 1 时 A 会写第 0 列（W21） | 续上 W21 |
| C-007 | qs8-f32-vcvt、qu8-f32-vcvt | 输入条件 | zero point 限定为 init 参数类型的范围（int8 / uint8） | L1 第 1 步：init 接收 int8_t/uint8_t 类型的 zero point | A ≠ Bopt：zero point = 128 时（W22） | **条件配对通过**（W22 被额度停止后由监督者代跑最终 `proof/check.py`，qs8/qu8 两项 VLEN 512/128/256 均 rc=0；单次运行，无独立复检）；证据包在 vegeta，未推送 |
| C-008 | f32-ibilinear（E2，W08） | 输入条件 | 四个行指针加 `input_offset` 后的读取窗口（含 `XNN_OOB_READS` 范围）都在同一个只读 float 数组内；窗口可以重叠、别名 | XNNPACK `resize-bilinear-nhwc` 经 `src/indirection.c` 构造的指针都是 `input + 偏移`，坐标夹在输入范围内，没有零缓冲区 | 无反例；用于避免"四行互不相交"这种更强的削弱 | 监督者按 L1 采用；**用户 11-07 确认**（设计上的妥协） |
| C-009 | f32-velu（E2，W09） | 输入条件 | params 中 `beta` 有限且非零 | XNNPACK `microparams-init.c:640-649` 恒设 beta = 1.0f | beta ∈ {0, ±Inf, NaN} 时 x·beta 产生 NaN，x86 与 RISC-V 的 NaN 符号位不同，按符号位选分支导致输出不同（例 x=-Inf, beta=0：A=0xBF800000，B=0x7FC00000）；原始不等价结论保留 | 监督者按 L1 采用；**用户 11-07 确认**（L1：XNNPACK 恒设 beta=1，不可达；原始 A≠B 保留） |
| C-010 | qs8-vprelu（E2，W07） | 输入条件 | input/slope/output zero point 在 int8 范围内 | XNNPACK `src/tensor.c` 的 `check_zero_point` 对 qint8 拒绝超出 int8 的 zero point | 无反例；只为避免标量 prelude（两侧共用）的 int32 UB，任意 int32 zero point 下差分仍一致 | 监督者采用（XNNPACK 自身校验支持）；11-07 按 W07 建议收窄为证明实际用到的部分（int32 范围合取 + zpo 在 int8 内） |
| V-005 | qu8-rdsum | 程序变体 | A_fixed：rows 计数改为 size_t（XNN-002） | XNN-002 | 原始 A ≠ Bopt：rows = 2^31 时 A 跳过计算 | QEMU 回归通过；QCP 证明被 QCP-004 阻塞 |
| V-006 | s8-rmax（E3-33，XNNPACK RVV） | 程序变体 | B_fixed：累加器合并改用尾部不变的 `__riscv_vmax_vv_i8m8_tu(vmax, vmax, vinput, vl)`（与 XNNPACK f32 模板一致） | XNN-003；RVV 1.0 允许 tail-agnostic 尾部写全 1 | A ≠ B（batch=VLMAX+r，`rvv_ta_all_1s`） | 已证明 A ≡ B_fixed（W04，VLEN 128/256/512；监督者 11-07 独立复检 rc=0，10 门禁全过） |
| V-007 | s8-rmax（XNNPACK HVX，E2/E3 HVX probe） | 程序变体 | `xnn_reduce_max_s8` 返回类型 float → int8_t（W03 工具规则 H7 的效果），消除负最大值时的越界转换 UB | XNN-004；C11 6.3.1.4 | 原版在最大值为负的输入上是 UB（UBSan 实测） | 修复版已证明（W03，check.py rc=0；监督者 11-07 独立复检 rc=0，9 门禁全过）；H7 需改成补丁形式 |

| C-011 | x8-lut（E2，W06） | 输入条件 | 输入数组可读长度 `N ≥ round_up(batch, 16)`（AVX2 源）/ `N ≥ round_up(batch, 128)`（HVX 目标）；只读、不写越界 | XNNPACK 公开 API `include/xnnpack.h:24-33`：`XNN_EXTRA_BYTES` = 16（x86）/ 128（Hexagon），调用者必须在张量数据后多分配这么多字节；round_up(batch,k) ≤ batch + k | 无条件时原始结论是越界读（UB），不是两侧输出不等 | 监督者采用（XNNPACK API 约定，与 C-010 同类）；W06 记作 C1、C3 |
| C-012 | x8-lut（E2，W06） | 输入条件 | AVX2 源的 `table` 16 字节对齐（`_mm_load_si128`） | XNNPACK `src/operators/unary-elementwise-nc.c:51` 用 `xnn_allocate_simd_memory` 分配查找表，对齐 `XNN_ALLOCATION_ALIGNMENT` = 64（x86，`src/xnnpack/common.h:384-386`） | 无条件时原始结论是未对齐载入（UB） | 监督者采用（XNNPACK 分配器保证）；W06 记作 C2 |
| C-013 | f32-ibilinear（E2，W08；W08 本地编号 C-009） | 观察设定 | 两侧输出数组的起始内容相同 | 两个内核都不写像素间 `output_increment` 的间隙，整数组比较只有在共同初始内容下才有意义 | 无反例；不缩小输入域，只规定比较的初始状态 | 监督者采用 |
| C-014 | f32-ibilinear（E2，W08；W08 本地编号 C-010） | 输入条件 | `input`/`weights`/`output` 两两不重叠 | 两个内核的这些形参都带 `restrict`，重叠即 UB | 无条件时结论是 UB | 监督者采用（C 语义） |
| C-015 | f32-vlrelu（E3-22，W02） | 输入条件 | 输入可读 `batch/4 + 3` 个 float（NEON u8 尾部整向量加载） | NEON kernel 声明 `XNN_OOB_READS`；XNNPACK 公开 API `XNN_EXTRA_BYTES` = 16 字节 = 4 float ≥ 3 | 无条件时 NEON 一侧是越界读（UB），不是输出不等 | 监督者采用（与 C-011 同类） |
| C-016 | f32-vcopysign（E3-36，W15） | 输入条件 | mag 和 sign 各可读 `batch/4 + 31` 个 float（取三个 ISA 的并集） | `include/xnnpack.h:28-32`：Hexagon 的 `XNN_EXTRA_BYTES` 是 128 字节（32 个 float），其他平台是 16 字节；NEON 只多读 3 个，HVX 多读 31 个，各自都在本平台的保证之内 | 无此条件时 HVX 一侧会越界读（UB），不是输出不同 |
| C-017 | NaN 相关的 E3 对（E3-09/10 f32-rmax、E3-23 f32-qs8-vcvt 等，以及没有简单修复的同类） | 输入条件 | 输入（以及初值、scale 乘积等进入计算的浮点量）不含 NaN | 用户 2026-11-09 裁定（P-NaN）：XNNPACK 对 NaN 行为未作规定，同一算子跨 ISA 不一致，整体算作一类错误。有简单修复的（例如 vexp 交换钳位操作数）证 A ≡ B_fixed，不使用本条件；没有简单修复的（例如 rmax 归约）在本条件下证等价，论文里写明这是缩小了的结论。原版 A≢B 和反例始终作为主结果 | 缩小结论，按用户决定采用 |
| C-018 | 所有逐元素 kernel，XNNPACK 测试里测过原地调用的那些：E2 的 vsigmoid、velu、x8-lut、qs8-vprelu；E3 的 vsqrt、vlrelu、vtanh、vexp、vhswish、f32/s8-vclamp、vcopysign、vcmul、qs8-vadd | 建模限制（设计妥协） | 输入、输出缓冲区两两不重叠，**不覆盖原地调用**（output 与某个 input 是同一块内存） | 用户 2026-11-09 裁定（P-alias）。XNNPACK 有意不给这些参数加 `restrict`，因为它支持并测试原地调用：`vunary-microkernel-tester.h:137` 的 `TestInPlace`、`vbinary-microkernel-tester.h` 的 `inplace_a/inplace_b`、`x8-lut.cc` 的 `inplace`。QCP 不建模 `restrict`，不重叠来自规格里的分离合取。原地调用需要另写规格、另做证明，代价未知，暂不做 | 缩小结论：论文写明"不覆盖原地调用"。不适用于：ibilinear（有 `restrict`，见 C-014）、qs8↔f32 vcvt（输入输出类型不同，无法原地）、rmax 归约（输出是标量） |
| C-019 | s8/u8-vclamp（E3-34，W12） | 输入条件 | 钳位下界 ≤ 上界 | `src/microparams-init.c:791/803` 中的 `assert(output_min < output_max)`，XNNPACK 自己的 init 契约 | lo>hi 时原版 A≢B（XNN-001），作为主结果保留 |
| C-020 | f32-vlrelu（E3-22，W02） | 输入条件 | 输入可读 `batch/4 + 3` 个 float | NEON kernel 声明了 `XNN_OOB_READS`，尾部整向量读最多多读 3 个 float；`include/xnnpack.h:28-32` 的 `XNN_EXTRA_BYTES`（非 Hexagon 平台为 16 字节）保证这些字节可读。与 C-016 同类 | 没有这个条件时，NEON 一侧会越界读（UB），而不是输出不同 |
| C-021 | f32-vcmul（E3-38，W27） | 输入条件 | 每个输入可读 `2n+3` 个 float | 两个 kernel 都声明了 `XNN_OOB_READS`，尾部 1..3 个 float 时会读整个向量；`include/xnnpack.h:28-32` 的 `XNN_EXTRA_BYTES` 保证这些字节可读。与 C-016、C-020 同类 | 没有这个条件时会越界读（UB）；这条条件不影响"不等价"结论 |
| C-022 | x32-transposec（W26） | 输入条件 | `block_width >= 1` 且 `block_height >= 1` | `src/configs/transpose-config.c` 中 tile_size=32；pthreadpool 的 `2d_tile_2d` 传给 task 的 tile 是 min(tile, range-start)，至少为 1（pthreadpool 源码不在仓库里，这一点依据它的文档语义） | 为 0 时有 9 个差分失败（W26），属于调用方不会触发的输入 |
| C-023 | f32-vtanh（E3-01，W13） | 输入条件 | 输入可读 `batch/4 + 3` 个 float | NEON kernel 声明 `XNN_OOB_READS`，尾部 `xnn_load_tail_f32` 整向量读；`include/xnnpack.h:28-32` 的 `XNN_EXTRA_BYTES` 保证可读。与 C-016、C-020、C-021 同类 | 没有这个条件时 NEON 一侧越界读（UB，QEMU 上已执行级复现）；FMA3 一侧用 maskload，不越界 |
| C-024 | x32-transposec（W26） | 输入条件（C 语义） | `PI + nin ≤ UINT64_MAX` 且 `PO + nout ≤ UINT64_MAX`：输入、输出数组尾后一位的地址可以表示，不回绕 | C11 6.5.6p8：指向数组对象尾后一位的指针必须有定义，所以任何合法 C 对象都满足这一条；QCP 的指针算术不按 2^64 回绕，需要把这一点写明 | 不缩小 C 的合法输入域；没有这一条时，entail 5_3 和 5_8 在 PO + nout = 2^64 处不成立（这个反例来自 QCP 的模型，不是真实程序） |
| C-025 | f32-vexp（E3-03，W19） | 输入条件 | 输入后面另外 3 个 float 可读 | NEON 尾部整向量 `vld1q_f32`，声明了 `XNN_OOB_READS`；依据是 `XNN_EXTRA_BYTES`。与 C-016、C-020、C-021、C-023 同类 | 没有这一条时 NEON 一侧越界读（UB） |
| V-008 | f32-vexp（E3-03，W19） | 程序变体 | B_fixed：FMA3 kernel 的指数钳位改为保留 NaN（`variants/b_fixed.patch`），属于 P-NaN 决定中的'有简单修复的就修复' | XNN-005（NaN 一类） | 原版 A≠B：NaN 输入时 A 得 NaN，B 得 +0.0，2^32 穷举复现 | 已证明 A ≡ B_fixed（W19；监督者 11-10 复检 rc=0） |
| C-026 | x32-transposec（W26） | 输入条件 | 输入数组可读 `nin = (block_height-1)*input_stride + 16*ceil(block_width/4)` 字节（整行 16 字节 tile 读取）。spec.c 中标为 `[VEKTO-C-候选 XNN_OOB_READS]` | 两个 kernel 都声明 `XNN_OOB_READS`；依据 `XNN_EXTRA_BYTES`。与 C-016、C-020、C-021、C-023、C-025 同类 | 没有这一条时会越界读（UB） |
| C-027 | qs8-vadd-minmax（E3-26，W25） | 输入条件 | 每个输入可读 `round_up(batch, 8)` 字节。spec.c 中标为 `[VEKTO-C-候选] 1` | 两个 kernel 都声明 `XNN_OOB_READS`；依据 `XNN_EXTRA_BYTES` | 没有这一条时会越界读（UB） |
| C-028 | qs8-vadd-minmax（E3-26，W25） | 输入条件 | params 属于 `xnn_init_qs8_add_minmax_scalar_params` 能产生的取值集合（`src/microparams-init.c:896-925` 中的 assert）。spec.c 中标为 `[VEKTO-C-候选] 2` | L1 第 1 步：XNNPACK 只通过这个 init 产生 params，与 E1 的 C-003（qu8-vadd）同类 | 在这个集合之外原版 A≠B，反例保留在 `difftest/cex.json` |
| C-029 | E1 gemm 类（c01 qd8-qc4w，c03 gemm/igemm） | 输入条件 | `nc > 16` 时 `cn_stride % 4 == 0` | XNNPACK `src/operators/fully-connected-nc.c:2929`、`convolution-nhwc.c:2784`：`.cn_stride = nr << log2_output_element_size`，对 f32 必然是 4 的倍数 | 没有这一条时，按字节部分重叠的输出 tile 会把 NaN payload 的差异暴露成非 NaN 的差异 |
| C-030 | E1 gemm 类（c03 gemm/igemm，c01 也适用） | 输入条件 | 活动输出行互不重叠：`(r*cm_stride + D) ∩ (s*cm_stride + D) = ∅`，D 是一行实际写入的字节范围 | XNNPACK `fully-connected-nc.c:155-163` 拒绝 `output_stride < output_channels`，2927-2929 设 `cm_stride = output_pixel_stride*sizeof(float)`；dynamic-fully-connected、batch-matrix-multiply 同理 | 输出行重叠时 A≠Bopt_fixed（有限数，c[8] 为 1.0 对 2.0，40 个配置复现），这些输入 XNNPACK 不会传入 |
| C-031 | E1 maxpool（c05，类似的指针表 kernel 也适用） | 输入条件（C 语义） | 输入行指针加上 input_offset、通道偏移后，仍落在同一个合法对象（或它的尾后一位）之内，两侧的地址运算都有定义 | C11 6.5.6p8：指针加法只在同一对象内（含尾后一位）有定义，Bopt 用 `char*` 加法，越出对象就是 UB；XNNPACK 的 indirection buffer 指向输入张量内部，input_offset 是合法偏移。与 C-024 同类 | 不缩小 C 的合法输入域；只排除让 Bopt 本身 UB 的地址。A 的 uintptr_t 模加法在这个域上与 B 一致 |
| C-032 | x8-transposec（E2 w36，SSE2 → RVV） | 输入条件 | 输入数组可读 `nin16 = (block_height-1)*input_stride + xt_last16(1,block_width)` 字节（SSE2 一侧整 16 字节读最后一个列组）；RVV 目标只读其前缀 `nin = (block_height-1)*input_stride + block_width`。spec.c 中标为 `[VEKTO-C-候选 XNN_OOB_READS]` | SSE2 kernel 声明 `XNN_OOB_READS`，依据 `XNN_EXTRA_BYTES`。与 C-026 同类，是 C-026 在 x8 上的实例 | 没有这一条时 x86 一侧越界读（UB）；监督者 11-22 按 L1 采用 |
| C-033 | x24-transposec（E2 w36，SSSE3 → RVV） | 输入条件 | 输入数组可读 `nin16 = (block_height-1)*input_stride + xt_last24(block_width)` 字节，`xt_last24(w) = 12*((w-1)/4)+16`（SSSE3 一侧在每行字节偏移 12×列组处整 16 字节读）；RVV 目标只读其前缀 `(block_height-1)*input_stride + 3*block_width`。spec.c 中标为 `[VEKTO-C-候选 XNN_OOB_READS]` | SSSE3 kernel 声明 `XNN_OOB_READS`，依据 `XNN_EXTRA_BYTES`。与 C-026 同类，是 C-026 在 x24 上的实例 | 没有这一条时 x86 一侧越界读（UB）；监督者 11-23 按 L1 采用 |

- `[VEKTO-C-032]`（11-12，c07 argmaxpool）：XNNPACK `include/xnnpack.h:24–32` 的额外空间约定：tensor 数据后至少 16 字节可读；模型只要求四 lane 读取需要的 C+3 个 cell 可读，不要求其已初始化。与 C-016 等同属 XNN_EXTRA_BYTES 族。
- `[VEKTO-V-009]`（11-12，c07 argmaxpool）：A_fixed 用 size_t 剩余计数并在最后一轮饱和减；Bopt_fixed 用 size_t 剩余计数，并在四处按严格比较掩码选择浮点值，索引沿用同一掩码。
- `[VEKTO-C-033]`（11-12，c16 qs8-vcvt）：XNNPACK qs8 cvt 的 init 参数域：input/output zero point ∈ [-128,127]，multiplier ∈ [1,32768]（依 init 函数）；原版反例在此域内。
- `[VEKTO-V-010]`（11-12，c16 qs8-vcvt）：Bopt_fixed（BOPT-005）：恢复 NEON 的次序：输入差取反后左移 7、与取负 multiplier 饱和乘、16 位饱和加 ozp 后再窄化。
- `[VEKTO-C-034]`（11-12，c15 qs8-vlrelu）：XNNPACK qs8 lrelu init 域：零点 ∈ [-128,127]，正倍率 ∈ [1,32768]，负倍率 ∈ [-32767,32768] 且非零；依据见包内 `spec/DOMAIN.md`。原版反例在此域内。
- `[VEKTO-V-011]`（11-12，c15 qs8-vlrelu）：Bopt_fixed（BOPT-004）：倍率在 int32 中取负后再窄化、`x-izp` 改为 `izp-x`，避免 +32768 直接转 int16 导致的符号翻转。
- `[VEKTO-M-ustride]`（11-12，库 v1.6.2，建模选择，非输入条件）：`size_t` 实参传给 RVV 跨步载入（ptrdiff_t stride）时，按 GCC/Clang RV64 LP64 的补码转换解码（u<2^63 取 u，否则 u−2^64）。C 标准中为实现定义行为。
- `[VEKTO-C-017b]`（11-12，用户批准）：运算全程不产生 NaN：所有浮点输入与参数非 NaN，且计算中不出现产生 NaN 的运算（如 0×Inf、Inf−Inf）。依据：XNNPACK PR #11652，维护者说明 NaN 传播是平台相关的、正确传播需 1.5–2× 性能代价；NaN 差异不视为 bug。用于 c03 及同类（c01、c05 等）。
- `[VEKTO-C-035]`（11-13，E2 f32-vmulcaddc，监督者批准）：`params->scalar.min` 与 `max` 非 NaN。依据：`src/operators/convolution-nhwc.c:922-942` 的 `check_output_range_f32` 在创建算子时对 NaN 的 min / max（以及 min>max）返回 `xnn_status_invalid_parameter`，release 构建同样生效。来源类别：XNNPACK 运行时强制。排除的反例：`min=NaN` 或 `max=NaN` 时 x86 与 RVV 的 max/min 对 NaN 的取舍不同。比 C-017 窄：数据与 weights 含 NaN 的输入仍被覆盖。
- `[VEKTO-M-field-distinct]`（11-17，用户批准；同日扩展：两字段地址均为有效 float 地址——非负、在地址范围内、4 字节对齐——且 4 字节区域不重叠）：`struct xnn_f32_minmax_params` 的 `scalar.min` 与 `scalar.max` 两个字段地址不同（若 QCP 的 float 资源按字节区间建模，则为两个 4 字节区域不重叠）；不指定具体偏移。依据：C 结构体中不同字段不重叠（C11 6.7.2.1）。用途：仅用于 c04 反例入口的形式非空见证，不进入任何等价结论。
- `[VEKTO-M-local-aligned]`（11-20，用户批准；建模前提，不缩小输入域）：源码中带 GNU `aligned(N)` 属性（`XNN_ALIGN(N)`）的局部或 static 数组，地址确为 N 字节对齐。做法：规则工具 R64 `--local-aligned-sidefile` 删除属性并逐条记入旁注文件，单元在每条记录对应的声明后插入一条 `qcp_assume_aligned(&arr[0], N)`（合同 `Ensure p % n == 0`），`check.py` 机械核对被证程序 = 工具输出 + 旁注文件每条记录恰一句。依据：GCC 文档对 aligned 属性的保证。用于：E2 w35 maxpool（`xnn_load_tail_safe_{s8,u8}` 的 `padded[16]`），w36 x24 SSSE3（`pos0..pos5`）。
- `[VEKTO-C-xpw-align]`（11-20，用户批准；输入域条件）：E2 w37 x8-packw x86 AVX2 源：`packed_weights % 4 == 0 && extra_bytes % 4 == 0`。依据：源码余数块 `((uint32_t*) out)[nb] = b[nb]` 以 4 字节整数写入 int8 输出，不满足时源程序在 C11 6.3.2.3p7 下为未定义行为，故等价性限定在源程序有定义的输入域；XNNPACK 867d5a34 的全部调用方（tester、benchmark：64 字节对齐缓冲、extra_bytes=0；算子路径 extra_bytes = nr×{0,4,8}）均满足（证据：w37 work/notes/align-evidence.md）。kernel 与头文件不检查此条件（调用约定）；x86 硬件上非对齐 4 字节写可执行，论文中须说明本结论是 C 语义下的等价。RVV/HVX 目标不需要此条件。
- `[VEKTO-M-ilp32]`（11-22，用户签字；建模前提，适用于所有 HVX 目标）：Hexagon 是 ILP32（指针、`size_t`、`long` 为 32 位），QCP 只有 LP64 模型，HVX 目标代码在证明中按 LP64 语义建模（包括 R66 在 HVX 单元上把 `(ptrdiff_t) size_t` 写成 `qcp_conv_u64_s64`）。依据：证明的输入域（尺寸 < 2^62）包含 Hexagon 上所有不发生 32 位回绕的调用；真实 Hexagon 上对象大小与地址都 < 2^32，合法指针运算不回绕；被证 kernel 的 C 代码不依赖指针宽度（没有 `sizeof(void*)`、`sizeof(long)` 一类写法，地址偏移由调用方以字节给出）；各 HVX 包的门禁在 `qemu-hexagon`（真实 ILP32）上实际运行原版 kernel 并做差分测试（实测证据，不是证明）。**证明未覆盖：** (1) 32 位回绕本身的行为（中间量超过 2^32 时 ILP32 回绕、LP64 不回绕；真实可达输入下不出现）；(2) 指针数组（如 maxpool 的间接指针数组和调用方给出的字节步长 `input_increment`）在证明中按 8 字节指针布局建模，真机为 4 字节；代码对两种宽度写法一致，但严格说证明的是 LP64 布局下的实例。用于：E2 w06 x8-lut、w33 x32-unpool、w34 xx-pad、w37 x8-packw 的 HVX 目标（此前隐含未登记，11-22 补登记），以及 w35 maxpool HVX。
