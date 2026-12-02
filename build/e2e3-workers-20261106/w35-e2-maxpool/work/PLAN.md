# W35 E2-13：s8-maxpool / u8-maxpool（9p），x86 → RVV + HVX —— 第一阶段 PLAN

日期 2026-11-13。状态：**第一阶段完成，停下等监督者审阅。没有生成目标代码，没有写证明，没有改仓库。** 本阶段做过的只读/探路动作列在 §10，全部在 `work/` 内。

## 0. 摘要

- 源：x86 上 config 实际注册的是 `xnn_s8_maxpool_minmax_ukernel_9p__sse41_u16`（SSE4.1）与 `xnn_u8_maxpool_minmax_ukernel_9p__sse2_u16`（SSE2）。RVV、HVX 在 s8/u8 的 maxpool config 里确实回退到 scalar（同一文件里 f32 已有 RVV、HVX 原生 kernel，s8/u8 没有）。
- 两个变体来自同一个上游模板（`src/f32-maxpool/maxpool.c.in`），算法完全相同，只差 SIMD 头文件和 max/min 的有符号性。按口径记 **4 次迁移**（s8、u8 各到 RVV、HVX），其中 s8/u8 是同一算子族的两个变体，逐个列出。
- 目标思路：**RVV** 手写，仿 `rvv.c.in` 的写法（LMUL=m2），保持源的"9 指针 + 前一遍输出"结构；**HVX** 用上游同一个模板、不改模板，换 `ARCH=hvx -D SIMD_SIZE=128` 实例化（上游 f32 的 HVX maxpool 就是这么来的），算法与源逐行同构。
- HVX 可行：只用整数/字节指令（vmax/vmin 字节、字节 splat、非对齐加载、`vstu_variable` 尾部存储）。已在 qemu-hexagon 7.2 `-cpu v67` 上用上游 `s8-hvx.h`/`u8-hvx.h` 原函数做 231200 项检查，0 不一致。
- **第二阶段的阻塞项（需要监督者安排）：**
  1. 规则工具：x86 两个源都被 R31 拒绝（恒等宏 `xnn_pre_store_impl`），主文件里的 3 个宏别名被错误地当成向量出参函数（参数类型 `int`），HVX 路径对同类宏也拒绝（`REQUEST-TOOL.md` T1、T2；可能还有 T3 遮蔽改名）。
  2. 统一库：x86 与 HVX 的"部分已初始化窗口"16/128 字节加载（`mixed_full` 变体）；`_mm_extract_epi16`；HVX 的 vmax/vmin/vsplat/memcpy 等；RVV 的 `vmax_vv_i8m2`、`vmaxu_vv_u8m2`（`REQUEST-INTRINSIC.md`）。
- 预期结论形态：**没有预期的原版不等价**（这是读代码得到的假设，还没跑任何差分），第二阶段按 L1 先做差分再证明。

## 1. 源 kernel 与注册

固定版本：`benchmark/XNNPACK` `867d5a344790802ee067be62f572c2e2722bf6fb`。完整 sha256 在 `PLAN-sha256.txt`（以下取前 16 位）。

| 变体 | 源文件（impl/ 将放逐字节原版） | sha256 | config 注册（`src/configs/maxpool-config.c`） | scalar 回退 |
|---|---|---|---|---|
| s8 | `src/s8-maxpool/gen/s8-maxpool-9p-minmax-sse41-u16.c` | `6b8af70f1c3a21ad` | `init_s8_maxpool_config`：136–137 行（`xnn_arch_x86_sse4_1`） | x86 无 SSE4.1：141–142 行；**RISC-V、Hexagon 都走最后的 `#else`：148–149 行**（`xnn_s8_maxpool_minmax_ukernel_9p__scalar_u1`） |
| u8 | `src/u8-maxpool/gen/u8-maxpool-9p-minmax-sse2-u16.c` | `3988a4e6b3621ebe` | `init_u8_maxpool_config`：174–175 行（`xnn_arch_x86_sse2`；x86 分支没有 scalar else，不影响本题） | **RISC-V、Hexagon 走 `#else`：182–183 行**（`xnn_u8_maxpool_minmax_ukernel_9p__scalar_u1`） |

- 对照：同文件 f32 有 RVV（99–101 行，`XNN_ARCH_RISCV && XNN_ENABLE_RISCV_VECTOR`，`rvv_u2v`）与 HVX（102–109 行，`XNN_ARCH_HEXAGON && XNN_ENABLE_HVX`，`hvx_u32`）；s8/u8 没有这两个分支，所以 RVV/HVX 当前落在 scalar。
- 源用到的头文件（只读，要进调用闭包）：`src/xnnpack/simd/s8-sse41.h`（`6a4afd765ac5bf49`）、`u8-sse2.h`（`0bd002d5df627d21`）、`unaligned.h`（`87614bc528d51400`）；模板 `maxpool.c.in`（`922633aaaa2d24b1`）；生成命令见 `scripts/generate-{s8,u8}-maxpool.sh`。
- config 路径与 `.inc`：`src/s8-maxpool/s8-maxpool-minmax.inc`、`src/u8-maxpool/u8-maxpool-minmax.inc` 当前没有 rvv/hvx 项。新增 kernel 的登记（`XNN_UKERNEL(xnn_arch_riscv_vector, …rvv_u2v, (2*xnn_init_hardware_config()->vlenb/sizeof(int8_t)), 9, int8_t, struct xnn_s8_minmax_params, xnn_init_s8_minmax_scalar_params)`、`xnn_arch_hvx` 同理）属于部署说明，**不属于证明对象**，只在报告里给出建议，不改仓库。
- 性能基线（本轮不测，记入 ledger）：`xnn_s8_maxpool_minmax_ukernel_9p__scalar_u1`、`xnn_u8_maxpool_minmax_ukernel_9p__scalar_u1`（上面的回退）。
- 调用方事实（决定条件，见 §4）：
  - `src/operators/max-pooling-nhwc.c:69–73`：`pooling_size == 0` 被拒，所以真实调用有 `kernel_elements ≥ 1`（我不把它加成条件，见下）。
  - `src/operator-run.c:1008–1023`：`xnn_compute_max_pooling` 以 `input_pixel_stride = 0` 调用 ukernel（kernel 签名里的该参数在运行时恒为 0；我也不据此缩小）。
  - `src/microparams-init.c:786–791`：`xnn_init_s8_minmax_scalar_params` 只有 `assert(output_min < output_max)`。两侧算法相同，不需要这个条件。

### 源的行为（读代码得到，第二阶段用差分核实）

每个输出像素：`o[ch] = min(max(max_{j<K} in_j[ch], lo), hi)`，`K = kernel_elements`，`lo = params->scalar.min`，`hi = params->scalar.max`。实现是：

- 第一遍读 9 个指针（`i0 = *i++`，`i1..i8 = (j < K) ? *i++ : i0`，源 53–60 行），每个加 `input_offset`；每 16 通道一块：`vmax018, vmax23, vmax45, vmax67 → vmax2345, vmax01678 → vacc`，再 `max(vacc, vmin)`、`min(vacc, vmax)`，`storeu`；尾部 `c = 1..15`：整向量加载（`xnn_load_tail_*`，**`XNN_OOB_READS`，读满 16 字节**）、同样的 max 树、`xnn_store_tail_*` 只写 c 个字节。
- 后续遍（`for (ptrdiff_t k = K - 9; k > 0; k -= 9)`，130 行）：再读最多 9 个指针（第 `j` 个仅当 `j < k`），`vprev` 读回输出（主块 `xnn_load_impl(o)`，尾部 `xnn_load_tail_safe_impl(o, c)`，只复制有效的 c 个字节到 16 字节局部数组，其余未初始化），`vacc = max(vprev, max树)`，`min(vacc, vmax)`，写回。
- `K = 0` 时源仍无条件读第一个指针（`i0 = *i++`），其余 8 个取 `i0`，`k = -9`，不进后续遍；源只有 `assert(output_pixels != 0)`、`assert(channels != 0)`（40–41 行），**没有 `assert(kernel_elements != 0)`**。目标保持同样的读法，所以 `K = 0` 也等价，不需要 `K ≥ 1` 的条件。
- 像素循环 `do { … } while (--output_pixels != 0)`（215 行）；`input += input_increment`（字节），`input_offset += input_pixel_stride`，`output += output_increment`（字节）。

## 2. 目标思路

### 2.1 RVV（手写；4 个目标中的 2 个）

文件名建议 `s8-maxpool-9p-minmax-rvv-u2v.c`、`u8-maxpool-9p-minmax-rvv-u2v.c`，写法仿上游 `src/f32-maxpool/gen/f32-maxpool-9p-minmax-rvv-u2v.c`（`rvv.c.in`）。LMUL = m2、SEW = 8；`vsetvl_e8m2` 取 `n`（RVV 1.0 的非确定三段模型，n 可以是合法范围内的任意值），向量长度无关。

逐点沿用源的算法：
- **指针读取与遍结构沿用 x86 源**：第一遍 9 个指针、后续每遍 9 个指针 + 读回前一遍输出、`k -= 9`、`i0 = *i++` 与 `j < K` / `j < k` 的条件读取、`input_offset` 的加法、像素循环的三个增量，全部与源一致。（上游 f32 的 RVV 用的是"8 个指针 + 前一遍输出、`k -= 8`"，两者消费的指针总数相同，但**我不照搬**，理由：ADDENDUM 第 1 条要求沿用源结构。这是 §9 的决定 D1。）
- **max 树**：`max01 = max(i0,i1)`、`max018 = max(max01,i8)`、`max23`、`max45`、`max67`、`max2345`、`max01678 = max(max018, max67)`、`vacc = max(max2345, max01678)`，与源同结构（源 `vmax01678 = max(vmax018, vmax67)`）。整数 max/min 满足结合律和交换律，所以结构不影响结果；仍保持一致以便逐步对应。
- **clamp**：`vmax_vx_i8m2(vacc, lo, n)` 再 `vmin_vx_i8m2(·, hi, n)`；u8 用 `vmaxu_vx`/`vminu_vx`。源是 `vmin/vmax = xnn_set1_*(params->scalar.min/max)` 后做向量-向量 max/min；`vx` 形与"splat 后 vv"逐 lane 相同（同一常数）。
- **通道循环**：`do { n = vsetvl(c); 9 次 vle8; max 树; clamp; vse8(o, v, n); o += n; c -= n; } while (c != 0)`；后续遍里 `vprev = vle8(o, n)`。没有尾部整向量读，所以目标侧没有 `XNN_OOB_READS`；目标只读源有效读取范围的子集（见 §4）。
- 不加 `assert(kernel_elements != 0)`（理由见 §1）；保留 `assert(output_pixels != 0)`、`assert(channels != 0)`（`channels == 0` 时 do-while 里 `vsetvl(0) = 0` 会死循环，所以这条 assert 在目标侧是真实需要的；源侧同样有）。
- 目标合同需求：RVV 缺 2 条（`vmax_vv_i8m2`、`vmaxu_vv_u8m2`，三个 VLEN 各一份），其余已有，见 `REQUEST-INTRINSIC.md` A。

### 2.2 HVX（由上游同一模板实例化；4 个目标中的另外 2 个）

- **做法：** 不手写算法。第二阶段用上游工具 `benchmark/XNNPACK/tools/xngen` 对**未改动的** `src/f32-maxpool/maxpool.c.in` 实例化：
  `xngen src/f32-maxpool/maxpool.c.in -D DATATYPE=s8 -D ARCH=hvx -D SIMD_SIZE=128 -o s8-maxpool-9p-minmax-hvx-u128.c`，u8 同理。这样源和 HVX 目标是**同一个模板的两个实例**，结构、max 树、clamp、两类遍历、尾部处理逐行一致，只差头文件（`src/xnnpack/simd/s8-hvx.h`/`u8-hvx.h`，仓库里已有，未改）。这是"沿用源的算法"的最强形式，也是上游 f32 HVX maxpool 的生成方式（`f32-maxpool-9p-minmax-hvx-u32.c` 的头注释就是同一模板）。命令实际能否跑通、生成文件能否编译，到第二阶段才验证（本阶段没有生成目标文件）。
- **HVX 可行性依据：**
  1. 头文件已存在，且使用的全是整数/字节/搬运指令：`Q6_Vb_vmax_VbVb`/`Q6_Vb_vmin_VbVb`（s8）、`Q6_Vub_vmax_VubVub`/`Q6_Vub_vmin_VubVub`（u8）、`Q6_Vb_vsplat_R`、非对齐 `HVX_UVector` 加载/存储、`Q6_V_vstu_variable`（尾部）。符合 ADDENDUM 第 7 条（只做整数/字节/搬运类）。
  2. **QEMU 实测：** `probe/hvx_probe.c`（本包内，**不是目标**）直接 `#include` 上游 `s8-hvx.h` 与 `u8-hvx.h`，调用 `xnn_max_{s8,u8}`、`xnn_min_{s8,u8}`、`xnn_set1_s8`（作 clamp 常数）、`xnn_loadu_*`、`xnn_storeu_*`、`xnn_load_tail_s8` + `xnn_store_tail_s8`（偏移 3 的非对齐目标）、`xnn_load_tail_safe_{s8,u8}` + `xnn_store_tail_{s8,u8}`，c = 1..127，200 轮随机，对照标量计算。命令：
     ```
     cd probe && zig cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv68+hvx_length128b -static -O1 -I<XNNPACK> -I<XNNPACK>/include -DNDEBUG -o hvx_probe.elf hvx_probe.c
     qemu-hexagon-static -cpu v67 ./hvx_probe.elf    # 输出：checks=231200 bad=0，rc=0
     ```
     （`zig`、`qemu-hexagon-static` 用 `research/sol-pipeline-comparison-20261030/tools/` 下的，QEMU 7.2。）说明 `vmaxb/vminb/vmaxub/vminub/vsplatb` 和 `vstu_variable` 在 QEMU v67 上可执行，且上游头文件的这些函数行为符合预期。注意：该探针用 `-DNDEBUG`（assert 去掉），与最终门禁的编译选项要在第二阶段对齐。
  3. 旧包 `w03-hvx-probe/work/s8-rmax-hvx-v2`（s8 rmax 的 HVX 包）已经有 `Q6_Vb_vmax_VbVb` 的 Coq 模型与差分，可作为库维护者补合同的起点。
- **HVX 一侧的已知难点（第二阶段才会碰到，现在列出）：**
  - `xnn_load_tail_safe_{s8,u8}` 用 `memcpy(&padded, input, n)`（`padded` 是局部 `HVX_Vector`，只有前 n 字节已写）后整向量读；需要 `memcpy` 合同与部分已初始化窗口的加载合同（`REQUEST-INTRINSIC.md` C）。
  - `xnn_set1_*` 体里对形参取地址；`xnn_loadu_*` 体是对 `HVX_UVector*` 解引用；它们是普通函数，要证明函数体（`REQUEST-TOOL.md` T4，可行性要在小单元里试）。
  - 工具对模板里的宏别名拒绝（`REQUEST-TOOL.md` T2）。
  - `xnn_store_tail_*` 的体是 `return Q6_V_vstu_variable(…);`（void 函数 return void 表达式，clang 接受；若平凡转发检查器不认，要么扩检查器，要么照常证明函数体）。
- HVX 的 `__HVX_ARCH__` 与向量长度（记入 ledger）：门禁用库差分所用的 `hexagonv67+hvxv68+hvx_length128b`，即 `__HVX_ARCH__ = 68`、`__HVX_LENGTH__ = 128`（统一 HVX 库报告 HVX-REPORT.md 的口径）；最终以第二阶段实际编译的宏值为准。

## 3. 等价命题与观察关系

对 x86 源 A（s8-sse41 / u8-sse2）与目标 B（RVV 三个 VLEN；HVX），在 `equivalent` 的前提下（§4）：两次调用后**所有被写入的输出字节**逐字节相等（每个像素写 `[output + p*output_increment, +channels)`，两侧写入集合相同），其余内存不变（frame）。观察关系是逐字节相等，不放宽。整数运算，没有 NaN/舍入问题（不需要 C-017）。

`equivalent` 的调用过程：用同一份输入、同一份指针表、同一份 params 先后调用 A 和 B（输出缓冲区各自独立），比较输出。

## 4. 预计登记的条件（逐条给来源类别；没有任何一条是为了证明方便）

| 编号 | 内容 | 来源类别 | 依据 | 排除的反例 / 说明 |
|---|---|---|---|---|
| C-018（沿用编号，**范围解释需监督者确认**，D5） | 输出缓冲区与所有输入数据行、指针表、params 两两不重叠 | 建模限制 | c05（f32-maxpool）已批准同一条件；这里的理由与逐元素 kernel 不同：池化不是原地算子，输出是另分配的张量，且第一遍写输出后后续遍还会读输入，重叠时两个 kernel 因分块粒度不同（16 / 32·64·128 字节）会给出不同结果，同样适用于 scalar 与 SSE | 不重叠是 XNNPACK 实际用法；只有重叠时 A、B 才可能不同 |
| C-031（沿用） | 行指针加 `input_offset`、通道偏移后仍落在同一个合法对象内（含尾后一位），指针算术有定义 | C 未定义行为 | C11 6.5.6p8；c05 已批准 | 不缩小 C 的合法输入域 |
| C-032（沿用，**需扩展到 16/128 字节窗口**） | 每个输入行的尾部整向量窗口（源 16 字节、HVX 128 字节）可读，不要求已初始化 | XNNPACK 运行时约定（`XNN_EXTRA_BYTES`，`include/xnnpack.h:24–32`；kernel 声明 `XNN_OOB_READS`） | 源尾部 `_mm_loadu_si128` 读满 16 字节，c<16 时越过有效通道；目标 RVV 只读 n 个字节 | 没有这条时源侧越界读（UB），不是输出差异。**未初始化**部分要靠库的 `mixed_full` 合同（`REQUEST-INTRINSIC.md` B.2），不能写成"已初始化"条件 |
| 新候选 `[VEKTO-C-候选] output_pixels != 0 && channels != 0` | 两者非零 | 只有 assert | 源 40–41 行 `assert(output_pixels != 0)`、`assert(channels != 0)`，模板与 scalar 同样；目标也保留 | 不等于缩小：源在这两个值为 0 时 `do-while` 下溢（2^64 次）或根本不写，目标死循环，都不是合法调用 |
| 不加 | `kernel_elements ≥ 1` | — | 源和目标对 K = 0 的行为一致（都读第一个指针） | 不需要；真实调用有 `max-pooling-nhwc.c:69–73` |
| 不加 | `lo < hi`、`input_pixel_stride = 0`、`channels` 的倍数 | — | 两侧同算法；调用方事实只作记录 | 不需要 |
| 建模选择 M | `vsetvl` 三段非确定模型、尾部任意值（RVV）；未初始化 lane 任意（统一库裁定）；局部 `padded`/HVX 向量的对齐来自 C 声明（w06 `vtail` 先例，ledger 记前提） | 我们自己的选择/统一库裁定 | COMMON-RULES 第 5 条；RULINGS | — |
| 环境前提（ledger） | x86：SSE4.1（s8）/ SSE2（u8），整数指令，MXCSR 无关；RVV：整数 max/min，无 frm/vxrm 依赖，`vstart = 0`；HVX：`__HVX_ARCH__` 与 128B | G | COMMON-RULES 第 7 条 | — |

没有 NaN、舍入或浮点观察的问题（C-017/C-017b 不适用）。预计**没有 R（观察放宽）、没有 V（程序变体）**；x86 源码一行不改（需要的话先写 FIX-PROPOSAL.md，目前没有这个需要）。

## 5. 需要的 intrinsic 清单（详见 `REQUEST-INTRINSIC.md`，已一次列全）

库：`intrinsics-v1.6.6`（`SHA256SUMS` sha256 `27623ca9…dc09`），核对脚本 `scratch/lib_audit.py`。

| ISA | 已有（直接用） | 缺 |
|---|---|---|
| RVV（每个 VLEN） | `vsetvl_e8m2`、`vle8_v_{i8,u8}m2`、`vse8_v_{i8,u8}m2`、`vmax_vx_i8m2`、`vmin_vx_i8m2`、`vmaxu_vx_u8m2`、`vminu_vx_u8m2`、`copy_vint8m2_t`、`copy_vuint8m2_t` | `vmax_vv_i8m2`、`vmaxu_vv_u8m2` |
| x86 | `_mm_{max,min}_{epi8,epu8}`、`_mm_set1_epi8`、`_mm_loadu_si128`/`_mm_load_si128`（full 变体）、`_mm_storeu_si128`、`_mm_storel_epi64`、`_mm_unpackhi_epi64`、`_mm_srli_epi{64,32}`、`_mm_cvtsi128_si32`、`unaligned_store_u{16,32}` | `_mm_extract_epi16`（u8）；loadu/load 的 `mixed_full` 变体（阻塞） |
| HVX | `Q6_V_vstu_variable`、`qcp_p_load/store_HVX_UVector_uint8_t`、`…_Vector_uint8_t`、`copy_HVX_Vector` | `Q6_Vb_vmax/vmin_VbVb`、`Q6_Vub_vmax/vmin_VubVub`、`Q6_Vb_vsplat_R`、int8 版 UVector load/store、`memcpy`、mixed_full 的 HVX 加载 |

x86 与 HVX 头文件里的 `xnn_*` 函数：`xnn_max_*`/`xnn_min_*`（`return INTRIN(a, b);`）是平凡转发，走脚本检查；`xnn_set1_*`（RVV 无）、`xnn_loadu_*`（含类型转换）、`xnn_load_tail_*`（`assert` + 转换）、`xnn_load_tail_safe_*`（switch 直通 / memcpy）、`xnn_store_tail_*`（多条指令）要证明函数体。

## 6. 规则工具现状（v1.21.0；只读试跑，没有加规则）

- x86 s8、u8：`--isa x86` 都被 R31 拒绝（T1）；在草稿副本里去掉恒等宏语句后 rc=0、120 条改写、无拒绝（诊断，不入包）。X-C 同时生成 `qcpo_xnn_load_impl(__m128i*, int)` 等错类型的宏操作（T2）。
- HVX：对上游 `f32-maxpool-9p-minmax-hvx-u32.c`（代理）的 `--isa hvx` 被 `MACRO` 拒绝（T2）。
- RVV：对上游 `f32-maxpool-9p-minmax-rvv-u2v.c`（代理）`--isa rvv` rc=0，59 条改写（含 R48 的 `cond ? *i++ : i0`），无拒绝。
- QCP 前端：`switch` 带直通（`xnn_load_tail_safe_*` 的结构）的最小例子 `scratch/switch-probe/sw.c` 在 QCP 2.1.4 下 rc=0，`Successfully finished symbolic execution`（只证明前端和符号执行接受，不代表后续 VC 好证）。
- 预警（`REQUEST-TOOL.md` T3）：嵌套作用域里的 `i0…i8`、`o`、`c` 遮蔽，c05 的 NEON maxpool 同结构需要用户签字的 QCP-007 改名补丁；这里尚未验证。

## 7. 可复用的旧包

| 旧包 | 内容 | 预计复用 |
|---|---|---|
| `w01-v2-template`（`f32-vadd-v2`）、`w06-e2-x8lut/work/pkg-v3-moved`、`w07-e2-qs8vprelu`、`w10-e2-f32vsigmoid/work/f32-vsigmoid-v3` | v2 包结构、`check.py` 全部门禁（合同逐字比较及变异、difftest 重跑、调用闭包、Print Assumptions 白名单、非空性见证、B1 扫描、规则工具钉死、可搬移），x86 X-C 单元的组织，w06 的 HVX 包（vtail 对齐前提、`vstu`） | 门禁框架与单元生成约 70–80%；x86 X-C 与 HVX 的单元组装有直接范例 |
| `build/e1-codex-20261111/c05-maxpool`（已批准） | 指针表输入、`mixed_full` 窗口、`size_t` 计数、遍结构、C-018/C-031 的 spec 写法、`MaxPool.ProgramEq`/`MemoryModel`/`PassFacts`/`CountFacts` 模型 | 约 40–60%：指针表、遍与计数的 Coq 模型可复用；浮点位/NaN 部分不需要，通道 lane 要从 f32 改成字节（max 用 Z 上的有符号/无符号比较），"A 中途写输出"的观察组织直接适用 |
| `c07-argmaxpool` | 同上 + 输入 stride 空隙、REQUEST-TAIL 的先例（部分初始化加载） | 作为 `mixed_full` 需求的先例；整核证明不复用 |
| `w04-e3-s8rmax`、`w17-e3-rminmax-family` | s8/u8 的 max/min lane 模型、RVV 的 e8 差分写法 | 约 30%：整数 lane 函数与 RVV 8 位差分脚手架 |
| `w03-hvx-probe/work/s8-rmax-hvx-v2` | HVX s8 `vmax` 模型与差分、HVX 单元组装 | 作为 HVX 具名函数的起点 |

跨变体复用：s8/u8 只差有符号性与几个 intrinsic 名，Coq 侧模型对符号性做参数化后约 80% 共用；4 个迁移 = 2 份 x86 源证明（s8、u8，各被 RVV 与 HVX 两个目标共用）+ 6 个 RVV 单元（2 变体 × 3 VLEN）+ 2 个 HVX 单元，共 10 个整核 QCP 单元。

## 8. 工作量估计（主观工程估计，没有对照实验）

| 步骤 | 内容 | 估计 | 外部依赖 |
|---|---|---|---|
| S1 | 冻结源（`impl/`、sha256）、确认回退、生成 RVV 目标与 HVX 模板实例、差分测试（目标/QEMU 对 scalar 与对 x86 源，覆盖 K = 0、1…20、通道 1…300、尾部、`input_offset`、min/max 边界，三个 VLEN、HVX），冻结 | 约 0.5–1 天 | 无（HVX 实例化要 xngen） |
| S2 | 门禁骨架、spec、观察关系、条件登记、非空性见证（从 c05 与 w06/w10 改） | 约 1 天 | 无 |
| S3 | 工具 T1/T2（/T3）→ 重新生成 lowered 单元 | — | **规则工具维护者** |
| S4 | 库：mixed_full、`_mm_extract_epi16`、RVV `vv`、HVX 全套及各自差分 | — | **库维护者** |
| S5 | 整核符号执行：x86 源每个变体约 4 个循环体、约 140 次 intrinsic 调用；RVV、HVX 单元相对较小。先用"第一遍 + 一个后续遍"的小单元摸规模，再上整核 | 小单元 ≤ 900 s；x86 整核预计 0.5–2 小时（w06 AVX2 整核 35–40 min 作参考）；单次超过 2 小时的命令写进 REPORT 交监督者 | — |
| S6 | 函数体证明：x86 `xnn_load_tail_safe_*`（switch 15 路直通 + 局部数组）、`xnn_store_tail_*`（按位分支）、HVX 对应；VC 证明（每遍/块的循环不变量，字节 lane 的 max 树） | 约 2–3 天（首个变体），第二个变体约 0.5–1 天 | — |
| S7 | 完整门禁 `proof/check.py`（从空目录，`--jobs 32`），再复制 `pkg/` 异地复检 | 每次约 1–2 小时 | — |

合计：不含 S3/S4 外部等待，约 4–6 个工作日量级；S3、S4 是关键路径，未收到工具与库之前 S5/S6 无法在 x86 与 HVX 侧推进。RVV 侧只缺 2 条 `vv` 合同，可以最先做。

## 9. 风险与需要监督者裁定的问题

**需要裁定（给出推荐）：**
- **D1 遍结构：** RVV 目标沿用 x86 源的"9 个指针 + 前一遍输出，`k -= 9`"（推荐），而不是上游 f32 RVV 的"8 + 前一遍，`k -= 8`"。理由 ADDENDUM 第 1 条；两者消费的指针总数相同、最终输出相同，但前者与源逐遍对应，证明更直接。若选后者，要在证明里用"全体指针取 max"的函数式规格代替逐遍对应，工作量更大。
- **D2 HVX 目标的来源：** 用上游同一模板、不改模板实例化（推荐），而不是手写 HVX。好处：算法与源逐行同构，且是上游自己的生成方式；代价：工具要接受模板里的宏别名（T2）。
- **D3 `mixed_full`（阻塞）：** 推荐由库维护者补 x86 与 HVX 的部分已初始化加载合同。我不会把"尾部窗口已初始化"写成输入条件（那是缩小输入域）。
- **D4 工具规则 T1、T2（阻塞）、T3（预警）：** 推荐 T3 做成规则（alpha 改名），不走人工补丁（4 个单元、同类 kernel 多，不可扩展）。
- **D5 C-018 在池化上的适用：** 沿用编号，但说明理由不是"原地调用"。请确认可以这样记，或另给编号。

**风险：**
1. QCP-006（外层 do-while 内带 Inv 的 for 后紧跟 if，段错误）：源的像素循环正是这种结构；w08 在 X-C 形式下没有触发，但不保证这里不触发。若触发，要走人工兼容改写（`manual-rewrites/`，需要预审和用户签字；w26 的 `bh = bh;` 补丁只对 transposec 签过字）。
2. QCP-007 同类遮蔽（T3）。
3. 部分已初始化加载：缺库支持则整个 x86 与 HVX 侧停住（D3）。
4. x86 整核 QCP 与 VC 规模：4 个循环体 × 9 次加载 + 十余次 max。先用小单元估计，再上整核；可能超过 2 小时。
5. HVX 头文件函数体里的取址、`HVX_UVector` 解引用、`return void`（T4）：现在无法判断，要在小单元里试。
6. u8 与 s8 的差异不只在名字：x86 的 u8 用 `_mm_extract_epi16`（库缺）、u8 SSE2 的 `xnn_store_tail_u8` 位测试写法与 s8 略不同（`8 * sizeof(uint8_t)`），两个变体的函数体要分别证明。
7. 假设"没有预期的原版不等价"尚未验证；若差分暴露出差异（例如重叠、`XNN_OOB_READS` 之外的读、HVX `vstu_variable` 对齐边界），按 L1 流程处理，不预先加条件。

## 10. 本阶段做过的事（均在 `work/` 内，原版源码与仓库没有改动）

| 动作 | 位置 | 结果 |
|---|---|---|
| 读 E2-COMMON、ADDENDUM、STARTER-KIT、三份 SUPERVISOR-NOTICE，源、config、模板、simd 头文件、c05/c07/w03/w06/w10 的相关文件 | — | — |
| 规则工具 x86 试跑（原版） | `logs/dry-s8.log`、`logs/dry-u8.log`、`scratch/dry-*` | R31 拒绝（T1） |
| 诊断试跑（草稿副本去掉恒等宏语句，不入包） | `scratch/diag/run_diag.py`、`logs/diag-run.log` | rc=0，120 改写；暴露 T2 |
| HVX/RVV 代理试跑（上游 f32 kernel） | `logs/proxy-hvx.log`、`logs/proxy-rvv.log` | HVX MACRO 拒绝；RVV rc=0 |
| 统一库核对 | `scratch/lib_audit.py`、`logs/lib_audit.log` | 缺项见 §5 |
| QCP switch 探针 | `scratch/switch-probe/`、`logs/switch-probe.log` | rc=0 |
| HVX QEMU 探针（上游 `s8-hvx.h`/`u8-hvx.h`） | `probe/hvx_probe.c`（sha256 `0d6a3e91…672`）、`probe/hvx_probe.elf` | `checks=231200 bad=0` |
| 文件哈希清单 | `PLAN-sha256.txt` | — |

`scratch/a.c`、`scratch/b.c`、`scratch/hvxprobe/p.c` 是本包更早的启动留下的文件（时间戳 17:45–17:49，早于我的第一个动作），我没有使用它们的结论。没有后台进程（QCP 探针和 QEMU 探针都已结束）。
