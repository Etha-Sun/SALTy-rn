# W38 PLAN（第一阶段）：E2-09 f32-vmulcaddc-minmax，x86 SSE → RVV

状态：只做了读码、小探针和规则工具干跑；没有生成目标代码，没有开始证明。监督者审完再进第二阶段。
`work/` 里已有：`impl/`（源原版）、`probe/`（min/max 语义探针）、`evidence/lowering-dryrun/`（规则工具干跑输出）、`REQUEST-INTRINSIC.md`、`logs/lowering-dryrun.log`。

## 0. 结论摘要

- **可做，只做 RVV**（HVX 不做，理由见第 4 节）。
- **推荐方案 A**（逐 tile 沿用源，LMUL=1，`vl=4`）；方案 B（按 VLEN 取宽条带，需要 gather）作为备选，列在第 3 节，**需要监督者裁定选哪个**。
- **NaN 与 C-017：** 这个 kernel 上 C-017 过强。只有 `min`/`max` 参数为 NaN 时两侧才有数值差异，而 XNNPACK 在创建算子时拒绝 NaN 的 min/max（`convolution-nhwc.c:925-939`）。数据或 weights 含 NaN 时两侧输出完全相同。建议登记一条更窄的条件（"min、max 非 NaN"），它比 C-017 弱，所以定理更强；若监督者坚持用 C-017，我可以照办。需要监督者批准（第 6 节条件 2）。
- **没有 FMA：** 源是分开的 `mul` 与 `add`，目标用 `vfmul` + `vfadd`，**不用** `vfmacc`。
- 缺 3 个 x86 intrinsic（`_mm_set1_ps`、`_mm_load_ps`、`_mm_min_ps`）和 2 个 RVV m1 intrinsic（`vfmul_vv_f32m1`、`vfadd_vv_f32m1`），已写进 `REQUEST-INTRINSIC.md`。
- 规则工具 v1.21.0 对源**干跑通过**：48 rewrites、0 rejections（`evidence/lowering-dryrun/`）。

## 1. 源 kernel 与注册位置

| 项 | 内容 |
|---|---|
| 源函数 | `xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x`，文件 `benchmark/XNNPACK/src/f32-vmulcaddc/gen/f32-vmulcaddc-c4-minmax-sse-2x.c`（XNNPACK `867d5a34`；已复制到 `impl/`，`cmp` 逐字节相同，sha256 `2524d85746ef4c37028a8bedadf6bc3a2a409ca808f5727a2d22065d8ae6fae2`） |
| 模板 | `src/f32-vmulcaddc/sse.c.in`（生成文件，不改） |
| x86 config 注册 | `src/configs/vmulcaddc-config.c:92-97`：`XNN_ARCH_X86 || XNN_ARCH_X86_64` 分支，`xnn_arch_x86_sse` 时选 `c4__sse_2x`，`channel_tile = 4`，`row_tile = 2`。x86 上没有 AVX/AVX2/AVX-512 版本，config 里也没有选 `c8__sse_2x`，所以 `c4` 就是实际注册的那个。`.inc` 里的注册：`f32-vmulcaddc.inc`（SSE 两条：c4、c8；c8 只出现在 .inc，不在 config） |
| 唯一的调用路径 | `src/operators/convolution-nhwc.c:569-573`：`group_input_channels == 1 && group_output_channels == 1 && kernel_size == 1 && 单位步长 && 无 padding` 时选 `xnn_microkernel_type_vmulcaddc`（即 1x1 depthwise）；`reshape_vmulcaddc`（`:3076-3112`）把 `n = groups*4`、`x_stride = input_pixel_stride*4`、`y_stride = output_pixel_stride*4` 传入；`operator-run.c:1735-1745` 的 `xnn_compute_vmulcaddc` 调 ukernel |
| RVV config 回退 | `vmulcaddc-config.c` 没有 RISC-V 分支（grep `riscv|RISCV` 无结果），落到最后的 `#else`：第 121-126 行，`xnn_f32_vmulcaddc_minmax_ukernel_c1__scalar_2x`，`channel_tile = 1`，`row_tile = 2` |
| HVX config 回退 | 同上（grep `hexagon|HEXAGON` 无结果），同一个 `#else` 分支 |
| 性能基线（留待以后） | `c1__scalar_2x`（`gen/f32-vmulcaddc-c1-minmax-scalar-2x.c`）。注意它的 `channel_tile = 1`，packed weights 布局和 c4 不同；把 RVV c4 目标接入 XNNPACK 需要 config 里加 RISC-V 分支并把 `channel_tile` 设为 4。这是 config 层的改动，不在本包的等价性范围内，ledger 里记一笔 |
| scalar c4 参考 | `gen/f32-vmulcaddc-c4-minmax-scalar-2x.c`（来自 `scalar.c.in`）：布局与 SSE c4 相同（tile 内先 4 个 scale 后 4 个 bias，尾部逐元素读 `w[j]` 与 `w[j+4]`），用作差分测试的 scalar 参考。它写成 `x*s + b`，要用 `-ffp-contract=off` 编译才是两次舍入；RISC-V 上 `math_max_f32/min_f32` 是 `__builtin_fmaxf/fminf`（`math.h:244-260`），NaN 行为与 `vfmax/vfmin` 相同 |

### 源的语义（要逐位复现的算法）

对每个输出元素（行 r、通道 j，j 属于 tile `t = j/4`，tile 内位置 `k = j%4`）：

```
acc = input[r][j]
acc = acc * scale[t*8 + k]        // _mm_mul_ps，单独一次舍入
acc = acc + bias[t*8 + 4 + k]     // _mm_add_ps，第二次舍入（无 FMA）
acc = max(acc, min_param)         // _mm_max_ps(acc, vmin)：acc 在前，vmin 在后
acc = min(acc, max_param)         // _mm_min_ps(acc, vmax)
output[r][j] = acc
```

- 行以 2 行为一组；`rows` 为奇数时最后一组 `i1 = i0`、`o1 = o0`（第二行重复写第一行，值相同）。
- 通道以 4 float 为一 tile；尾部 `c ∈ {4,8,12}` 字节（1..3 个 float）时源仍整向量读 input（`XNN_OOB_READS`）和整 tile 读 weights（对齐加载），只存 1..3 个 lane（`_mm_storel_pi` 两个 lane，`movehl` 后 `_mm_store_ss` 一个 lane）。
- weights 的 packed 布局：每 4 通道一个 tile，8 个 float：`[s0 s1 s2 s3 b0 b1 b2 b3]`（`src/reference/packing.cc:4944-4969`），不足 4 的最后一个 tile 里空位不写（`packed_weights += cr - cr_block_size`）。

## 2. min/max 语义的探针结果（已执行，`probe/`）

`probe/run_minmax.sh`（本轮重跑，该目录在本轮开始时已存在，来自上一次启动，以本轮输出为准）：10 个特殊值（qNaN、sNaN、+0、-0、1、-1、+Inf、-Inf、denormal、2）取 `acc × min × max` 的全部 1000 个组合，x86 用 gcc 真机跑 `_mm_max_ps` + `_mm_min_ps`，RVV 用 zig + QEMU 7.2 跑 `vfmax.vf` + `vfmin.vf`，VLEN 128/256/512 输出逐字节相同。

| 情形 | 结果 |
|---|---|
| `min`、`max` 都非 NaN（`acc` 取遍 NaN、±0、±Inf 等） | 数值上 **0 个**差异；比特上只有 11 个不同，全是 ±0 符号（x86 的 `maxps/minps` 在两数相等时返回第二个操作数，RVV 返回 +0 优先）。默认观察关系"数值相等或两边都是 NaN"下相等，所以**不需要新的观察关系** |
| `min` 或 `max` 是 NaN | 246 个组合违反观察关系。具体反例：`acc=1.0, min=NaN, max=2.0`：x86 输出 `2.0`，RVV 输出 `1.0`；`acc=1.0, min=1.0, max=NaN`：x86 输出 NaN，RVV 输出 `1.0` |

原因：SSE 的 `maxps/minps` 任一操作数为 NaN 时返回第二个操作数，RVV 的 `vfmax/vfmin` 返回非 NaN 的那个。`acc` 是 NaN 而 `min`、`max` 不是时，两者都得到 `min` 钳位后的值，一致。

**L1 判定：** 第 1 步，NaN 的 min/max 在 XNNPACK 里进不来：`convolution-nhwc.c:925-939` 的 `check_output_range_f32` 对 NaN 的 `output_min`/`output_max` 返回 `xnn_status_invalid_parameter`（`:941` 另外拒绝 `min > max`，本包用不到）。所以按 L1 第 1 步，这是我们漏掉的原始约束，补到 `equivalent` 的输入域，来源类别"XNNPACK 运行时强制"。"原版 A ≢ B（NaN 的 min/max）"作为主结论保留，并由门禁在 C 级（x86 gcc 真机与 QEMU RVV）复现上面的两个反例。

## 3. 目标思路

### 方案 A（推荐）：逐 tile 沿用源，`vl = 4`，LMUL = 1

目标函数名 `xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv_2x`，文件 `f32-vmulcaddc-c4-minmax-rvv-2x.c`，签名、`restrict`、`XNN_OOB_READS`（目标不越界读，但沿用声明以便和源互换）、params 结构与源一致。结构与源逐行对应：

- 外层 `do { if (rows < 2) { i1 = i0; o1 = o0; } ... rows = doz(rows, 2); } while (rows != 0);`，指针与步长算术与源相同。
- 主循环 `for (; c >= 4*sizeof(float); c -= 4*sizeof(float))`：`vl = __riscv_vsetvl_e32m1(4)`（AVL=4 ≤ VLMAX，所以 `vl` 恰为 4，三个 VLEN 下相同）；`vle32` 读 `w`（scale）和 `w+4`（bias），两行各 `vle32` 读 input；`vfmul_vv`、`vfadd_vv`、`vfmax_vf(acc, params->scalar.min)`、`vfmin_vf(acc, params->scalar.max)`；`vse32` 存回。运算顺序、两次舍入、max 在前 min 在后，与源一致。
- 尾部（1..3 个 float）：`vl = __riscv_vsetvl_e32m1(c / sizeof(float))`（AVL 在 1..3，`vl` 恰为 AVL），同样的运算，一次 `vse32` 存 `vl` 个 lane。内存效果与源的 `storel_pi` + `store_ss` 相同（都只写前 `vl` 个 float）；目标不整向量读 input，也不整 tile 读 weights，比源少越界读。
- 标量边界用 `vfmax_vf/vfmin_vf` 取 `params->scalar.min/max`，不需要 splat，与源的 `_mm_set1_ps` 逐 lane 等价。

**算法逐位性：** 逐元素的运算序列和两次舍入与源相同；唯一不同的是 min/max 在 ±0 和 NaN 边界上的取舍规则（见第 2 节），在默认观察关系和 `min/max` 非 NaN 条件下等价。

**为什么推荐 A：** (1) packed weights 布局（4 通道一个 tile）是 config 的 `channel_tile = 4` 决定的，与源完全共用同一块 weights 内存，等价性陈述不需要加入"重打包"；(2) 和源的循环结构一一对应，证明可以把 x86 与 RVV 两边各自对着同一个函数式规格做，不必做 gather 的下标证明；(3) 算法不改，符合 ADDENDUM 第 1 条。**缺点：**每个迭代只用 4 个 lane，在 VLEN > 128 上没有利用更宽的向量。向量长度无关性体现在输出不依赖 VLEN，而不是吞吐随 VLEN 增长。

### 方案 B（备选）：按 VLEN 取宽条带

用 `vsetvl_e32m2`（或 m1）一次处理 `vl` 个通道（多个 tile）：scale 和 bias 在 packed 布局里是 4 个一组交替存放，宽条带必须用 `vluxei32`（下标 `idx(j) = (j/4)*32 + (j%4)*4` 字节，bias 加 16）收集。需要的额外 intrinsic：`vluxei32`、`vid`、`vsrl`、`vsll`、`vand`、`vadd`，每个都要三个 VLEN 的合同和差分测试。条带宽度改变后，两行的存储顺序和源（按 tile 交替两行）不同，在输出行重叠时结果会不同，所以要多一个"输出行互不重叠"的条件（本来按 XNNPACK 就成立，见条件 3）。工作量约为 A 的 2–3 倍（gather 下标的证明和新合同）。**我不推荐在本轮做 B；如果监督者希望演示"VLEN 自适应"，建议 A 完成后再作为同一算子的第二个变体加上。**

### 目标生成的记录方式

按 ADDENDUM：写 `target-gen/`，每次尝试记改了什么、失败原因，定稿后冻结 sha256 写进 ledger `target_generation`。差分测试：目标（QEMU RISC-V，VLEN 128/256/512）对 scalar c4 参考（`-ffp-contract=off`）和对 x86 源（本机 gcc 真机）比较；用例覆盖 `rows ∈ {1,2,3,4,5,…}`、`channels ∈ {4,8,12,16,20,…,尾部 1..3 float 都有}`、`input_stride/output_stride` 取等于通道字节数、大于通道字节数、input_stride 为 0；特殊值 ±0、±Inf、denormal、NaN 数据；min/max 取 ±0、±Inf、负值、min==max；随机输入。观察用"数值相等或两边 NaN"，同时统计比特级差异数（预期只有 ±0 符号）。变异测试：把 `vfmul+vfadd` 换成 `vfmacc`（应被抓出）、把 `vfmax`/`vfmin` 顺序对调（应被抓出）、少存一个 lane。

## 4. HVX：不做

按 ADDENDUM 第 7 条（只做整数、字节、搬运类算子的 HVX）和 E2-COMMON："HVX 浮点"一节。这个算子是 `f32` 乘加加钳位，HVX 目标要用 qf32 或 IEEE sf 指令；QEMU 7.2 与 11.1.3 都没有实现，所以没有可执行的差分对象。不探路，不写 HVX 目标。HVX 的 config 同样回退到 `c1__scalar_2x`（见第 1 节），在 ledger 里写明。

## 5. 需要的 intrinsic 清单

完整表格见 `REQUEST-INTRINSIC.md`。摘要（基于 `intrinsics-v1.6.6`）：

| ISA | 已有 | 缺（已请求） |
|---|---|---|
| x86（源） | `_mm_loadu_ps`、`_mm_storeu_ps`、`_mm_mul_ps`、`_mm_add_ps`、`_mm_max_ps`、`_mm_movehl_ps`、`_mm_storel_pi`、`_mm_store_ss`、`qcp_copy___m128` | `_mm_set1_ps`、`_mm_load_ps`（需要 16 字节对齐前提）、`_mm_min_ps` |
| RVV（目标，m1） | `__riscv_vsetvl_e32m1`、`vle32_f32m1`、`vse32_f32m1`、`vfmax_vf_f32m1`、`vfmin_vf_f32m1` | `vfmul_vv_f32m1`、`vfadd_vv_f32m1`（备选：改用 LMUL=2，库里 m2 的这些已全有） |
| HVX | — | — |

`XNN_FORCE_REALIZATION`（空的 `asm volatile`）由规则工具 R27 去掉，不需要合同。

## 6. 预计登记的条件

来源类别：A=屏蔽已知 bug；B=XNNPACK 运行时强制；C=只有 assert；D=C 未定义行为；E=我们自己的选择。沿用已有编号能沿用的就沿用，新条件先标 `[VEKTO-C-候选]`，等监督者审。

| # | 条件 | 依据 | 排除的反例 | 类别 | 编号 |
|---|---|---|---|---|---|
| 1 | `input`、`weights`、`output`、`params` 两两不重叠 | 源和目标的这四个形参都带 `restrict`，重叠即 C 未定义行为（C11 6.7.3.1） | 无限制时结论是 UB | D | 沿用 C-014 |
| 2 | `params->scalar.min`、`params->scalar.max` 非 NaN | `convolution-nhwc.c:925-939`：NaN 的 output_min/max 创建算子时返回 invalid_parameter；`xnn_init_f32_minmax_scalar_params`（`microparams-init.c:590-598`）原样存值 | `acc=1.0, min=NaN, max=2.0`：x86 得 2.0，RVV 得 1.0；`min=1.0, max=NaN`：x86 得 NaN，RVV 得 1.0（`probe/`） | B | **新（候选），比 C-017 弱**。数据与 weights 含 NaN 不需要条件。若监督者不批，退回 C-017 |
| 3 | `rows ≥ 1`，`channels ≥ 4` 且 `channels % 4 == 0`（字节）；`input_stride`、`output_stride` 是 4 的倍数；`output_stride ≥ channels`（各输出行互不重叠） | 源的三条 assert（`:33-35`，`rows != 0`、`channels != 0`、`channels % sizeof(float) == 0`；`channels ≥ 4` 由后两条推出）；步长是 `pixel_stride << log2_element_size`（`convolution-nhwc.c:3088-3090`），所以是 4 的倍数（也满足 C11 6.3.2.3p7 的 `float*` 对齐要求）；`output_channel_stride ≥ output_channels` 在创建时检查（`:662-671`） | assert 违反或步长不是 4 的倍数时，源按 C 是未定义行为；输出行重叠时 2 行并行的存储顺序可能影响结果（A 方案顺序与源相同，但 QCP 规格为了分离逻辑要求区域互不重叠） | C + B + D | 新（候选）；`output_stride ≥ channels` 与 C-030 同类 |
| 4 | input 可读窗口 `≥ (rows-1)*input_stride + 16*ceil(channels/16)` 字节（含源尾部的整向量读） | 源声明了 `XNN_OOB_READS`；`include/xnnpack.h:24-32` 的 `XNN_EXTRA_BYTES` | 没有这条时源尾部整向量读越界，是 UB | B（XNN_OOB_READS 约定） | 新（候选），与 C-016/020/021/023/025/026/032 同类。库里 `qcpo__mm_loadu_ps` 要求整个窗口是已初始化的 `FloatArray::full`，沿用 C-032 的处理方式，由监督者确认 |
| 5 | weights 16 字节对齐；weights 可读 `8*ceil(channels/16 字节)` 个 float（packed 后的整 tile）；尾部 tile 的空位是任意已定义值，只有被丢弃的 lane 受影响 | `_mm_load_ps` 是对齐加载；packed 缓冲区由 `xnn_get_pointer_to_write_weights`（`operator-utils.c:24-43`：无 weights cache 时 `xnn_allocate_simd_memory`，有 cache 时 `reserve_space` 并 `memset` 为 0；大小是 `XNN_ALLOCATION_ALIGNMENT` 的倍数）分配，x86 上 `XNN_ALLOCATION_ALIGNMENT = 64`（`common.h:386`），tile 是 32 字节所以每个 tile 都对齐；缓冲区大小 `round_up_po2(groups, channel_tile)` 个元素（`convolution-nhwc.c:198-201`），所以整 tile 读在界内；空位不写（`packing.cc:4956、4968`；无 cache 路径下空位内容不确定，有 cache 路径为 0）。**待核实：**weights cache 返回的指针（`reserve_space`）是否保证 16 字节对齐，第二阶段看 `src/weights-cache.c` 后写进条件依据 | 不对齐的 weights 使源的 `_mm_load_ps` 触发硬件异常/UB；空位的值只影响不存储的 lane | B + D | 新（候选），与 C-012 同类（`table` 16 字节对齐） |
| 6 | 两侧输出数组起始内容相同（行间隙不被写） | 两个 kernel 都只写每行 `channels` 字节，整数组比较要求共同初始内容 | 无反例；只为让整数组比较有意义 | E（观察设定） | 沿用 C-013 |
| 7 | **不适用 C-018** | 四个指针形参都带 `restrict`（C-018 不适用的情形），已被条件 1 覆盖 | — | — | — |
| 8 | 地址算术不回绕（`(uintptr_t)i0 + input_stride` 等） | C11 6.5.6p8 | — | D | 沿用 C-024 的思路；第二阶段规则工具改写后再确认需要不需要单列 |

环境前提（写进 `ledger.json`）：x86 MXCSR 为 RNE，DAZ/FTZ 关闭；RVV `frm = RNE`；`vsetvl` 采用非确定三段模型（A 方案下 AVL ≤ 4 ≤ VLMAX，所以 `vl` 恰为 AVL）。
观察关系：默认"数值相等，或两边都是 NaN"（`spec/observation.v`）。**没有新增 R、V、M 类偏离**：不改源码（规则工具干跑通过，不需要 `FIX-PROPOSAL.md`）。

## 7. 可复用的旧包与预计复用比例

| 来源 | 复用什么 | 比例（估计） |
|---|---|---|
| `w08-e2-f32ibilinear`（SSE 源 → RVV；已证并通过） | SSE 一侧：`__m128` 出参形式（X-C）合同用法、`__m64` 建模（`typedef float __m64`）、`_mm_storel_pi` / `movehl` / `store_ss` 尾部存储的证明方式、`uint_full_undef` strategy、`FloatArray`/`OutFloatArray` 规格、`restrict` 不重叠条件（C-014）、C-013 的输出初值设定、SSE 块证明生成脚本 `gen_checked.py`、`entailer!` 的 `nia` 挂起处理（改 `entailer_with ltac:(lia)`） | SSE 证明骨架和脚本约 60%；本 kernel 没有四指针表，只有 2 行 × tile 循环，规格更简单 |
| `w10-e2-f32vsigmoid`（AVX → RVV m2；已通过，审计修复版 v3/move5） | **包骨架与门禁**：`check.py`（合同完全相等、差分测试在门禁里重跑、规则工具入包并钉住 sha256、`status.json`、B1 扫描、包搬移自检、阶段并行）、`proof/lib/*`、`spec/observation.v`、目标生成记录格式、RVV 三个 VLEN 的证明组织 | check.py 与 lib 约 90%（改文件名、合同清单、条件） |
| `w09-e2-f32velu` | 只借差分测试的 harness/变异测试脚本（`target-gen/harness.c`、`mutants.sh`、`compare.py`）。注意它在 ledger 里的最近记录是"x86 lowering 被拒（旧工具）"，不是证明参考 | 脚本约 50% |
| `w01-v2-template/work/f32-vadd-v2` | v2 包结构样板；RVV f32 的 `vle32/vse32/vfadd` 合同和规格形式 | 结构 100% |
| E1 `c15`、`c16` | 简报让看 RVV 向量乘加的写法；这两个是 qs8 的整数 kernel（vlrelu、vcvt），没有浮点 mul/add 的写法可抄，只能参考三个 VLEN 的 RVV 证明组织。浮点 `vfmul/vfadd/vfmax/vfmin` 的写法参考 w10 的 `f32-vsigmoid-rvv-rr2-p5-div-u2v.c`（`:49-61`） | 低 |

## 8. 工作量估计与风险

**工作量（第二阶段）：** 小到中等，比 w08（4 指针表 + 多块）和 w10（长 p5 多项式）都简单：

1. 目标生成与差分测试：约 1 次尝试，小（目标约 70 行）。
2. spec.c / observation / bridge / 函数式规格：1 个 `vmulcaddc_run` 规格（行、tile、尾部），按 w08/w10 改。
3. x86 SSE 证明：1 个 kernel 函数体，2 个分支（主循环、尾部）× 2 行，加 `rows<2` 的别名分支；这是最重的部分。
4. RVV 证明：三个 VLEN，结构与 x86 对应，更短。
5. 比较器 / spec 两层、门禁、witness：照 w10 复用。

预计完整 `check.py` 在当前机器负载下约 2–3 小时（w08 约 2 h 57 min，w10 约 2 h 13 min），第一次整核之前先小单元摸清规模。

**风险：**

1. **`rows` 奇数时的别名：** `i1 = i0`、`o1 = o0`，最后一组两次存储写同一地址。分离逻辑里 `o0` 与 `o1` 不能各占一个资源，需要在整个迭代（主循环加尾部）里对 `rows ≥ 2` 做分支。这是循环不变量的主要复杂度来源；两侧都有。
2. **QCP 的 do-while：** 外层是 `do { … } while (rows != 0)`，内含 `for` 和条件尾部。若 QCP 在 do-while 附近崩溃，按 COMMON-RULES 走人工审核的兼容改写（补丁 + 说明 + QEMU 差分），需要用户签字，不能自己写临时脚本。干跑只证明规则工具接受源，没有试 QCP。
3. **`uintptr_t` 指针算术：** 步长按字节，经 `(uintptr_t)` 转换；规则工具干跑已接受，但 QCP 对跨对象的指针算术（最后一组之后指针指向对象外）的处理要实测，可能需要与 C-024 同类的"不回绕"条件。
4. **越界读与未初始化：** 条件 4/5 依赖库里 `FloatArray::full`（已初始化）的 `loadu` 合同，对 XNNPACK 实际只保证"可读、不保证已初始化"的情况是保守的；沿用 C-032 的做法，监督者确认。
5. **库缺项：** 3 个 x86、2 个 RVV intrinsic 没有就无法开始整核 QCP。第二阶段开始前需要库更新；可以先做目标生成、差分测试、spec 草稿。
6. **±0 符号：** 默认观察关系下相等；如果以后有人把观察关系收紧到比特相等，这个 kernel 会有 ±0 反例（`probe/` 里 11 个）。已在 ledger/报告中写明。
7. **方案 A 的利用率：** 见第 3 节；这是设计取舍，不是正确性风险。

## 9. 需要监督者裁定的事项

1. **方案 A 还是 B？** 我推荐 A（理由见第 3 节）。
2. **NaN：** 条件 2 用"min、max 非 NaN"（我的推荐，比 C-017 弱）还是 C-017？
3. **m1 还是 m2？** 我推荐 m1（需要库补 `vfmul_vv_f32m1`、`vfadd_vv_f32m1`）；不想补的话改 m2，无需补 RVV。
4. 条件 4/5 的未初始化读按 C-032 处理是否同意。

## 附录：本轮执行的命令与证据

- 读码：XNNPACK `867d5a34`（`git log -1` 验证）。
- 规则工具干跑：`python3 tools/rvv_ptr_lower/rvv_ptr_lower.py impl/f32-vmulcaddc-c4-minmax-sse-2x.c --isa x86 --out-dir evidence/lowering-dryrun --config tools/rvv_ptr_lower/config.json`，rc=0，`rewrites=48`、`rejections=0`、`xc=3`；`rvv_ptr_lower.py` sha256 `431eba80b86ab16821d5ba05bcbd7babbae20226ba84a02fbeccb8677292c37c`，`config.json` sha256 `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`；日志 `logs/lowering-dryrun.log`，产物哈希 `evidence/lowering-dryrun.sha256`。这是可行性检查，最终包里要重新生成并钉死。
- min/max 探针：`bash probe/run_minmax.sh`（gcc `-O1 -msse2` 真机、zig `-target riscv64-linux-musl -mcpu=baseline_rv64+v` + `qemu-riscv64-static -cpu rv64,v=true,vlen={128,256,512},vext_spec=v1.0`），三个 VLEN 输出相同；统计：1000 个组合中 263 个比特不同，其中 `min/max` 非 NaN 的组合有 11 个比特不同、0 个数值不同，NaN 的 min/max 有 246 个违反观察关系。
- 库缺项检查：`grep` `intrinsics-v1.6.6/x86/x86_contracts.h`（有 `qcpo__mm_{loadu,storeu,mul,add,max,movehl,storel_pi,store_ss}_ps`/`pi`/`ss`，没有 `set1_ps`、`load_ps`、`min_ps`）和 `rvv/rvv_contracts_vlen128.h`（m1 有 `vsetvl_e32m1`、`vle32/vse32_f32m1`、`vfmax/vfmin_vf_f32m1`，没有 `vfmul_vv/vfadd_vv_f32m1`；m2/m4 有）。
- 进程：本轮没有长时间后台任务，没有残留的 coqc/qcp。
- 在线资料：没有使用 WebFetch/WebSearch。
