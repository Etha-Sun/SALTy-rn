# W39 PLAN（第一阶段）：E2 qu8-vprelu / vpreluc / vrpreluc（AVX2 → RVV）

状态：只做了读源码、读旧包、核对统一库，没有生成目标代码、没有开始证明。XNNPACK 固定版本 `867d5a34`。`work/probe/` 里只有一个核对库的小脚本 `chk_lib.py`（只读库头文件）。

## 0. 摘要（先看这一节）

- **范围是 3 个 kernel，不是 1 个。** 配置里 `op/opc/ropc` 三个槽都是 AVX2 u16：`vprelu`（两个数组）、`vpreluc`（b 是单个标量）、`vrpreluc`（b 是单个标量，反向 PReLU）。w07 只做了 qs8 的 `vprelu`，**qs8 的 `vpreluc/vrpreluc` 没有做过**，所以 vpreluc / vrpreluc 在 w07 里没有现成包可复用，只能复用 vprelu 的框架。按 ADDENDUM 第 8 条，三个变体逐个列出、分别证明、分别报告，算一个算子族的三个 RVV 目标。
- **HVX：不做**（依据见第 3 节）。
- **与 w07 的关键差异：**(a) 数据是 u8（`vzext`/`cvtepu8`），输出用 `packus`（有符号 i16 → 无符号 u8 饱和），目标侧窄化要多一步 `vmax 0`；(b) **w07 的包使用的是自带的 per-worker 合同，不是统一库 v1.6.6**，而起步包第 7 条要求只能用统一库，所以 AVX2 单元和 RVV 单元的合同都要换成库合同，**VC 的形状会变，w07 的手写引理和策略只能部分复用**；(c) 规则工具从 w07 的 v1.14 升到 v1.21.0，lowered 输出要重新生成；(d) 统一库里缺 9 个 intrinsic（RVV 7 个、x86 2 个），需要 `REQUEST-INTRINSIC.md`，第 5 节列全。
- **预期结论：** A≡B，无反例，不需要 C-017/C-017b（NaN 在 magic-bias 加法之前就被 clamp 吃掉，最终观察是 u8 字节，w07 已经对 NaN/Inf/±0/denormal 乘子证明过同一个核心引理）。条件只有 C-018、C-010 的 qu8 版本、XNN_OOB_READS 的建模。
- **阻塞点：** 缺库 intrinsic（RVV 的 u8 输出路径一定要用到 `vse8_v_u8m1`、`vnclipu_wx_u8m1` 等）；整包检查预计每个 kernel 超过 2 小时（w07 全量约 3.5 h），要交监督者运行。

## 1. 源 kernel 与注册位置

x86 config：`src/configs/binary-elementwise-config.c`，函数 `init_qu8_vprelu_config`（1636–1663 行）：

| 槽 | 行 | AVX2 kernel | 源文件（`src/…/gen/`） |
|---|---|---|---|
| `op_ukernel` | 1643 | `xnn_qu8_vprelu_ukernel__avx2_u16` | `qu8-vprelu/gen/qu8-vprelu-avx2-u16.c` |
| `opc_ukernel` | 1644 | `xnn_qu8_vpreluc_ukernel__avx2_u16` | `qu8-vpreluc/gen/qu8-vpreluc-avx2-u16.c` |
| `ropc_ukernel` | 1645 | `xnn_qu8_vrpreluc_ukernel__avx2_u16` | `qu8-vrpreluc/gen/qu8-vrpreluc-avx2-u16.c` |

- `init` = `xnn_init_qu8_vprelu_scalar_params`（1646 行；定义在 `src/microparams-init.c:1027-1049`），`element_tile = 16`（1647 行）。选择条件：`XNN_ARCH_X86||X86_64`（1637）且 `XNN_ENABLE_AVX2` 且 `arch_flags & xnn_arch_x86_avx2`（1642–1643）。没有 AVX512/SSE 变体，AVX2 是 x86 上唯一的 SIMD 实现，所以源 = AVX2 u16，没有偏离 BRIEF 的建议。
- config 入口：`xnn_init_qu8_vprelu_config`（1864 行），由 `src/operators/binary-elementwise-nd.c:125` 取用。
- 三个 kernel 同属一个 `.inc` 注册（`src/qu8-vprelu/qu8-vprelu.inc` 等：`xnn_arch_x86_avx2` + `xnn_arch_none` 的 scalar u1/u2/u4/u8）。
- **RVV 回退 scalar（已确认）：** `init_qu8_vprelu_config` 里只有 x86 分支和 `#else`，没有 `XNN_ARCH_RISCV` 分支；RISC-V 走 `#else`（1657–1663 行）：`xnn_qu8_vprelu_ukernel__scalar_u8` / `vpreluc_…scalar_u8` / `vrpreluc_…scalar_u8`，`init` 同上，`element_tile = 8`（1662 行）。
- **HVX 回退 scalar（已确认）：** 同一个 `#else`（1657–1663），整个 `init_qu8_vprelu_config` 没有 `XNN_ARCH_HEXAGON` 分支。
- **性能基线**（本轮不测，记入 ledger）：上述三个 `scalar_u8` kernel。
- 三个 AVX2 源文件与 qs8 版本的差异（`diff` 已核对）：只有 `int8_t→uint8_t`、`_mm256_cvtepi8_epi32 → _mm256_cvtepu8_epi32`、`_mm_packs_epi16 → _mm_packus_epi16`，以及函数名。其余（参数 prelude、16/8/尾部三段循环、fp32 clamp、magic bias）逐行相同。`params` 共用 `union xnn_qs8_vprelu_scalar_params`（`microparams.h:151-162`），布局与 w07 相同。

三个 kernel 之间的差异（`diff` 已核对）：
- `vpreluc`：不加载 `b` 数组，`slope = (int32_t)*input_b - slope_zero_point` 在循环外标量算好，`_mm256_set1_epi32(slope)`；`vacc = a_sub<0 ? a_sub*vslope : a_sub`，scale 取 `positive_multiplier/negative_multiplier`。
- `vrpreluc`：同上但比较和选择的对象是 `vslope`：`vcompare = (0 > vslope)`，`vacc = vcompare ? a_sub*vslope : vslope`；正向乘子换成 `rprelu_positive_multiplier`。
- `vpreluc/vrpreluc` 对 `input_b` 只读 1 个字节（标量解引用），对 `input_a` 同样有 XN_OOB_READS（尾部 `_mm_loadu_si128` 读 16 字节）。

## 2. 目标思路：逐位沿用 AVX2 的算法

沿用 w07 的 RVV 目标（`w07-e2-qs8vprelu/work/target/qs8-vprelu-rvv-u1v.c`，已批准）的结构：`vsetvl_e8m1` 的 do-while 循环，数据 e8m1 → 中间 i32/f32 m4，LMUL 说明同 w07。常数、运算顺序、fp32 clamp（先 max 再 min）、magic bias 12582912.0f、`0x4B400000 - zpo` 都不变。目标名沿用 w07 的命名风格：`xnn_qu8_vprelu_ukernel__rvv_u1v`、`xnn_qu8_vpreluc_ukernel__rvv_u1v`、`xnn_qu8_vrpreluc_ukernel__rvv_u1v`（文件放 `target/`，风格像 `gen/`，签名与 params、`XNN_OOB_READS` 约定与 AVX2/scalar 一致；RVV kernel 只读 `batch` 字节，不加 `XNN_OOB_READS`，与 scalar 版一致——已核对 `qu8-vprelu-scalar-u1.c` 的签名没有该宏，AVX2 版有）。

与 w07 的差异只有输入扩展和输出窄化两处：

| AVX2（qu8） | RVV 目标 |
|---|---|
| `_mm256_cvtepu8_epi32(_mm_loadu_si64(a))` | `vle8_v_u8m1` → `vzext_vf4_u32m4` → `vreinterpret_v_u32m4_i32m4`（零扩展，取值 0..255，重解释为 i32 无损） |
| `packs_epi32(lo,hi)` → `packus_epi16(x,x)`：i32 → i16 有符号饱和，再 i16 → u8 **有符号输入、无符号饱和**（负数 → 0，> 255 → 255） | `vnclip_wx_i16m2(x, 0, RNU)`（与 packs_epi32 同，shift 0 无舍入）→ `vmax_vx_i16m2(·, 0)` → `vreinterpret_v_i16m2_u16m2` → `vnclipu_wx_u8m1(·, 0, RNU)`；两步合起来 = clamp(x, 0, 255)，与 packus 的饱和一致（含 mn/mx 任意取值时 vout 越出 [0,255] 的情形，不依赖 vout 一定落在 0..255） |
| `_mm_storeu_si64 / si32 / si16 / extract_epi8` 的 8/4/2/1 字节尾部存储 | `vse8_v_u8m1(output, v, n)`，`n` = vsetvl 返回值（RVV 天然不需要尾部分支） |

- `vpreluc`：标量 `slope` 在循环外计算，循环里 `vsub_vx` 取 a_sub，`vmslt_vx(a_sub,0)`，`vmul_vx_i32m4(a_sub, slope)`，`vmerge_vvm`；scale 与 vprelu 同一写法（`vfmv_v_f` + `vfmerge_vfm`）。
- `vrpreluc`：比较对象是 slope 本身。用向量形式保持与 AVX2 同构：`vmv_v_x_i32m4(slope)` → `vmslt_vx_i32m4_b8(vslope,0)` → `vmul_vx(a_sub, slope)` → `vmerge_vvm(vslope, vprod, vcompare)`；scale 用 `rprelu_positive_multiplier` / `negative_multiplier`。（备选：因为 slope 是标量，可以用 `if (slope<0)` 提到循环外，但那是改算法结构，不采用。）
- `vsetvl`：RVV 1.0 三段非确定模型，尾部任意（沿用 w07/库的 `vsetvl_rel`）。VLEN 128/256/512 都要证；`vle8_v_u8m1`、`vsub_vx_i32m4`、`vmul_vx_i32m4` 等库里已有（三个 VLEN 的头文件都核对过，见 `probe/chk_lib.py` 输出）。
- 目标生成记录：每次尝试的改动、失败原因、冻结 sha256 写进 `ledger.json` 的 `target_generation`。对 w07 目标的改动很小，预期 1–2 次尝试。
- 目标冻结前的差分测试（RVV QEMU 7.2 + 11.1.3、VLEN 128/256/512）对 scalar 参考 + AVX2（本机真跑）逐字节比较：batch 1..4099（含 16/8 的边界和尾部 1..7）、mode 含任意 int32 zero point、任意 float 乘子（NaN/Inf/denormal/±0）、mn/mx 任意（含 vout 越界的情形，专门验 `packus`/`vmax+vnclipu` 一致）。

## 3. HVX 是否可行：不做

依据：
1. 算法含 **fp32 乘法**（`vfpacc = (float)vacc * vscale`）、fp32 max/min、fp32 加 magic bias、`int32→float`；要逐位复现 IEEE 单精度，HVX 需要 qf32 / IEEE sf 指令。QEMU 7.2 与 11.1.3 都没有实现这些指令（E2-COMMON "HVX 浮点" 一节）。ADDENDUM 第 7 条：浮点算子只做 RVV。
2. 不能把它改成纯整数定点来绕开：那会换算法，违反 ADDENDUM 第 1 条（且 fp32 乘子含 NaN/Inf/denormal，整数路径无法逐位对应）。
3. 与 w07（qs8-vprelu）的 HVX 结论一致（w07 REPORT「HVX」一节）。
4. 本包的整数部分（`vzext`/`vsub`/`vmul`/`vmax`/饱和窄化）HVX 可做，但单独做半个算子没有意义，也没有可执行验证的完整目标；不做。

本轮 HVX 不产出目标，ledger 的 HVX 项写 `not done: float algorithm requires qf32/IEEE sf, not executable in QEMU`。

## 4. 复用清单（旧包 w07 → 本包）与差异

w07 路径：`build/e2e3-workers-20261106/w07-e2-qs8vprelu/work/pkg-v3/`（已批准，条件见 `APPROVAL.json`）。

| 部分 | 复用程度 | 说明 |
|---|---|---|
| `proof/check.py`（约 790 行，9 阶段 + v3 门禁：contract_eq、difftest 重跑、wrapper_exec、closure、witness、status.json） | ~85% | 改包名、kernel 列表、库路径与哈希、条件；如果拆成 3 个包，三份 check.py 由同一模板生成 |
| `spec/observation.v`（`outputs_related x y := x = y`） | 100% | u8 输出字节逐位相等，对 u8 值同样适用 |
| `PreluCore.v`（`prelu_core_x86_rvv`：x86 `min/max_ps` 与 RVV `vfmin/vfmax` 的逐元素等价，含 NaN/Inf/±0/denormal；`magic_add_zeq` 等） | ~80% | fp32 clamp / magic-bias 部分原样可用；需要新增 u8 饱和的整数部分（`clamp(x,0,255)` 两侧等价，`vmax+vnclipu` 对 `packus`）和 `a,b ∈ [0,255]` 的输入域 |
| `PreluSpec.v` 的 `prelu_list`（参考函数） | 需要改写 ~50% | 输入从 int8 换 u8；输出饱和从 [-128,127] 换 [0,255]；vpreluc/vrpreluc 各需一个标量 slope 版本和一个反向版本 |
| `spec.c`（`equivalent`） | ~90% | `CharArray` → `UCharArray`、类型、函数名；vpreluc/vrpreluc 的 `input_b` 只要求可读 1 字节；其余（C-010、C-018、OOB 的 `batch+16`、params 的 8 个 store）同 |
| `proof/bridge/compare.c` + 比较器引理 | ~90% | 比较器对字节 u8 同样适用（需核对 `UCharArray` 版本） |
| bridge VC 手证（`PreluBridge/hand.v`，101 行）+ 策略集（去规则 21 的拆分） | ~80% | 数组谓词换成 `UCharArray` 后需要重核对 |
| `witness/NonEmpty.v` + `gen/witness_stmt.py` | ~85% | 具体见证值换成 u8；C 布局前提沿用 |
| 脚本 `gen_body*.py`、`gen_avx_unit.py`、`annotate.py`、`where_annot.py` 等 | ~70% | 生成逻辑通用，但 AVX2 单元的 cut 事实/不变式要为库合同重新设计 |
| **AVX2 单元的 QCP 注释 + 手写引理**（`PreluAvx/hand.v.in` 405 行，19 条；`avx_char_strategy_proof.v` 201 行） | **~40–50%，不确定** | w07 的 AVX2 合同是自带的 per-lane 直接形式（`X86Lanes.v` + `x86_decls.h`），本包要用统一库的 X-C 形式（`qcpo__mm256_*`，`UIntArray::full(.., 8, X)` 列表谓词，函数 `x86_mm256_*`）。VC 的形状会变，手证引理必须逐条重读；循环不变式、尾部事实（`TAIL_FACTS`、`CUT_FACTS`）的思路能沿用，整核 QCP 的规模（w07 约 89 min，接近 7200 s 上限）要重新摸。我还没有实测，不拿百分比当承诺 |
| **RVV 单元**（`PreluRvv/`，137 VC / VLEN） | ~60% | 合同换库版本（库已有同名 `vle8/vsub/vmul/...`，w07 的策略可以沿用）；窄化路径多 3 个 intrinsic、`vse8` 换成 u8 版，VC 数略增 |
| `contracts/{rvv,x86}`（w07 自带的合同和 Coq lane 函数） | **不复用** | 起步包要求只用统一库，不在包里定义合同 |
| 规则工具快照 `tool/rvv_ptr_lower`（v1.14.0） | **换成 v1.21.0** | `--isa x86` / `--isa rvv`，记 sha256；lowered 输出重新生成，对比 w07 的 v1.14 输出 |
| difftest（`difftest/`：lane 函数 + wrapper_exec + 整核 QEMU 差分） | ~70% | lane 函数的差分测试现在由库提供；本包保留整核差分和 wrapper_exec |

**整体复用估计：**框架、门禁、规格、比较器、bridge 证明、核心数值引理、见证大体可复用（我估计占本包新工作量的一半以上）；成本最大的一块——AVX2 单元的 380 个 VC 的证明和整核 QCP 调参——因为合同换库而只能部分复用，这是估计里最不确定的部分。

**vpreluc/vrpreluc 相对 vprelu 的额外工作：**这两个 kernel 比 vprelu 少一个数组（标量 slope），AVX2 单元的状态更少，预期符号执行规模不会超过 vprelu；但各需要自己的 `*_list` 参考函数、合同、bridge、见证。**建议先把 vprelu 做通，再用模板生成另外两个。**

## 5. 需要的 intrinsic（统一库 v1.6.6 缺项，一次列全）

库路径：`build/e2e3-workers-20261106/intrinsics-v1.6.6/`（SHA256SUMS 以 `27623ca9` 开头）。下面的缺项用 `rvv/rvv_contracts_vlen{128,256,512}.h`、`x86/x86_contracts.h`、`x86/ops.json` 逐名核对过（`probe/chk_lib.py` 对 RVV 三个 VLEN 的结果一致）。**提交到 `REQUEST-INTRINSIC.md` 的草稿如下**（第二阶段开始时写成文件）。

**RVV（三个 VLEN 都要）：**

| # | intrinsic | 用处 | 建议语义 |
|---|---|---|---|
| R1 | `__riscv_vzext_vf4_u32m4` (u8m1 → u32m4) | 三个 kernel 的输入扩展（vprelu 两个数组、vpreluc/vrpreluc 一个） | 每个 lane 零扩展；库里只有 `vzext_vf4_u32m8`，缺 m4 |
| R2 | `__riscv_vreinterpret_v_u32m4_i32m4` | 同上，重解释为 i32 | 位保持；库里只有 `u32m8→i32m8`、`u32m1→i32m1` |
| R3 | `__riscv_vmax_vx_i16m2` | 窄化：把 i16 的负数饱和到 0 | 有符号逐 lane `max(x, s)`；库里只有 `vmax_vx_i16m4`、`i8m2` |
| R4 | `__riscv_vreinterpret_v_i16m2_u16m2` | 同上 | 位保持；库里只有 `i16m4→u16m4` |
| R5 | `__riscv_vnclipu_wx_u8m1` (u16m2 → u8m1，shift 参数 + vxrm) | 窄化 u16 → u8 无符号饱和 | 和库里的 `vnclipu_wx_u8m2` 同一个 `rv_vnclipu_16_8_general_list`，只是 m1；shift 0 + RNU |
| R6 | `__riscv_vse8_v_u8m1` | 写 u8 输出 | 前 vl 个 lane 写入内存，尾部不写；库里只有 `vse8_v_i8m1/m2/m4/mf2`、`u8m2/m8`，缺 u8m1（`vle8_v_u8m1` 已有） |
| R7 | `__riscv_vmv_v_x_i32m4` | 仅 vrpreluc：广播标量 slope | 每个 lane = 标量；库里有 `i32m8`、`u32m1/2/8`、`i16m4/8`，缺 i32m4 |

已有、直接使用（三个 VLEN 都确认存在）：`vsetvl_e8m1`、`vle8_v_u8m1`、`vsub_vx_i32m4`、`vmslt_vx_i32m4_b8`、`vmul_vv_i32m4`、`vmul_vx_i32m4`、`vmerge_vvm_i32m4`、`vfmv_v_f_f32m4`、`vfmerge_vfm_f32m4`、`vfcvt_f_x_v_f32m4`、`vfmul_vv_f32m4`、`vfmax_vf_f32m4`、`vfmin_vf_f32m4`、`vfadd_vf_f32m4`、`vreinterpret_v_f32m4_i32m4`、`vnclip_wx_i16m2`。

**x86（X-C 形式 `qcpo_*`，两个缺项）：**

| # | intrinsic | 用处 | 建议语义 |
|---|---|---|---|
| X1 | `_mm256_cvtepu8_epi32`（`__m128i` → `__m256i`，取低 8 字节零扩展） | 三个 kernel 的输入 | 库里有 `_mm256_cvtepi8_epi32`（符号扩展），语义对应改成零扩展，`x86_mm256_cvtepu8_epi32 : list Z -> list Z` |
| X2 | `_mm_packus_epi16`（两个 `__m128i` → `__m128i`） | 三个 kernel 的输出打包 | 每个 i16（有符号）饱和到 [0,255]，16 个 u8 lane，前 8 个来自第一个操作数、后 8 个来自第二个（本包只用 `(x,x)`）；库里有 `_mm_packs_epi16`（饱和到 i8）和 `_mm_packs_epi32`，缺 packus |

x86 其余所有用到的 intrinsic 都已在库里（`set1_epi32/ps`、`sub_epi32`、`cmpgt_epi32`、`blendv_epi8/ps`、`mullo_epi32`、`cvtepi32_ps`、`mul/max/min/add_ps`、`castsi256_ps`、`castsi256_si128`、`extracti128_si256`、`packs_epi32`（128 位）、`setzero_si256`、`loadu_si64/si128`、`storeu_si64/si32/si16`、`srli_epi64/epi32`、`extract_epi8`）。

其余涉及的函数不是 intrinsic：`XNN_UNLIKELY` 是宏；`_mm_loadu_si64`/`_mm_storeu_si*` 的 polyfill 展开由规则工具处理，w07 已经走通。

## 6. 预计登记的条件 / 偏离

| 编号 | 类别 | 内容 | 依据 | 来源类别 |
|---|---|---|---|---|
| C-018 | V（建模限制） | 输入、输出缓冲区两两不重叠，不覆盖原地调用 | 用户 11-09 裁定；XNNPACK 的原地测试见 CONDITIONS C-018 | 我们自己的选择（建模限制） |
| C-010（qu8 版，沿用 C-010 的文字，不加 int8/uint8 范围） | C | `mn - zpo`、`mx - zpo`、`1262485504 - zpo` 在 int32 范围 | 标量 prelude（两侧共用，AVX2 源与 scalar 都有）里的有符号溢出是 C UB；qu8 的 zero point 由 `tensor.c:72-75` `check_zero_point` 限制在 [0,255]（`quint8`），`xnn_init_qu8_vprelu_scalar_params`（`microparams-init.c:1046-1047`）固定 `output_min=0, output_max=255` | C 未定义行为 + XNNPACK 运行时强制 |
| 输入可读长度（沿用 w07 的建模，也标 `[VEKTO-M-…]` 并写依据） | M | `input_a`（以及 vprelu 的 `input_b`）可读 `batch+16` 字节，AVX2 内核带 `XNN_OOB_READS`，尾部迭代读 16 字节；超出 `batch` 的字节不影响结果；RVV 目标只读 `batch` | `XNN_OOB_READS` 约定与 `XNN_EXTRA_BYTES`（`include/xnnpack.h`，E2 的 C-011 同类） | XNNPACK API 约定 |
| params 联合体布局前提（只用于非空性见证，不进等价性证明） | G | w07 已记录：字段 k 在 `params_pre+4k`，对齐、地址范围 | w07 `ledger.json` | 我们自己的选择（仅见证） |
| 环境前提 | G | RVV `frm=RNE`、`vxrm=RNU`（仅 shift 0 的 vnclip/vnclipu，无舍入影响）、VLEN 128/256/512、tail-agnostic；x86 MXCSR=RNE、DAZ/FTZ 关 | COMMON-RULES 第 7 条 | — |

**不预计需要**：C-017/C-017b（NaN）——乘子可以是 NaN/Inf，`vfpacc` 可能是 NaN（`0×Inf`），但 `max_ps(vfpacc, minf)` 在 x86 对 NaN 返回第二个操作数 `minf`，RVV 的 `vfmax_vf` 返回非 NaN 操作数 `minf`，两边在 magic-bias 加法之前都去掉了 NaN，输出是 u8 字节，NaN 位不可见（w07 `prelu_core_x86_rvv` 已覆盖）。**不预计有原版不等价结论**；这一条在差分测试里重新验证，如果真出现反例，按 L1 处理。

## 7. 包结构建议（需要监督者确认，我先按推荐方案做）

三个 kernel 每个单独跑一次整核 QCP（AVX2 一侧 w07 约 89 min）和三个 VLEN 的 RVV 检查（约 1 h），一个包里串起来会很长。**推荐：3 个互相独立、各自自包含的包** `pkg-vprelu/`、`pkg-vpreluc/`、`pkg-vrpreluc/`，由同一套模板脚本生成，共用文件（`PreluCore.v` 等）按字节相同复制并校验哈希；这样监督者可以并行复检，`spec.c` 仍然只含一个 `equivalent`。备选：一个包内含三份 spec 和三套阶段，但 `spec.c` 要装三个 `equivalent`，与"spec.c 只含 equivalent"的口径冲突。如果您倾向备选，请在审 PLAN 时说明。

## 8. 工作量估计

以 w07 为参照（w07 是同模板、含库外合同；LEDGER 记它是一个较大的任务）：

- 目标生成 + 差分测试（3 个）：小，1–2 次尝试；先做。
- 写 `REQUEST-INTRINSIC.md` 后，在库补齐之前能做的：目标、差分、spec/bridge/比较器、核心引理（含 u8 饱和）、规则工具 v1.21 对 impl 与目标的 lowering 检查、RVV 与 AVX2 单元中**不依赖缺项**的部分（AVX2 单元依赖 X1/X2，RVV 单元依赖 R1–R7，所以单元本身要等库）。
- 库补齐之后：vprelu 的 AVX2 单元（最大的一块，380 个 VC 级别的整核证明和手证引理重写）→ vprelu 的 RVV 单元 → bridge/见证 → 整包门禁。vpreluc、vrpreluc 在 vprelu 通了之后用模板复制，预期单个比 vprelu 轻。
- 整包门禁每个包预计超过 2 小时（w07 的 pkg-v3 约 3.5 h，当时没能在 2 h 会话时限内跑完），**要写进 REPORT 交监督者在不受限的环境里运行**；三个包共 3 次。

## 9. 风险

1. **库缺项（R1–R7、X1、X2）**：不补库，AVX2 单元和 RVV 单元都无法写，只能先做不依赖库的部分。
2. **AVX2 单元换库合同后的 VC 规模与时间不确定**：w07 的整核 QCP 约 89 min、历史上有 timeout（pa14）；库合同是列表谓词形式，符号执行的行为可能与 w07 的 per-lane 形式不同，要先用小单元（900 s 内）摸清再上整核（`timeout` 最多 7200 s、96 GiB）。
3. **w07 手写引理的可迁移性**：19 条 AVX2 手证引理绑定 w07 的合同形状，换库后需要重写的比例未知。
4. **窄化路径的语义**：`packs_epi32 → packus_epi16` 与 `vnclip → vmax → vnclipu` 的等价要依赖库里 `rv_vnclip_32_16`、`rv_vnclipu_16_8_general_list` 的具体定义（含 vxrm=RNU、shift 0），以及 mn/mx 任意时 vout 越界的情形；这是本包相对 w07 唯一的新数学内容，我打算在核心引理里单独证、再用差分测试（含越界 vout 构造用例）核对库定义的忠实性。
5. **vpreluc/vrpreluc 的 `input_b` 单字节读**：规格里 `UCharArray::full(input_b, 1, B)`；AVX2 在循环外做标量解引用，规则工具与 QCP 对 `*input_b`（`uint8_t` 读）应无问题，但第一次做，要小单元确认。
6. **单次门禁运行超过 2 h**：只能交监督者跑；开发期的 `--only` 部分运行不能当通过证据。
7. **QCP 已知缺陷**：B1（按值结构体）靠工具的 X-C 指针形式避开，交包前用 `scan_goal.py` 扫描；`addr_of_arrow_field_inv` 不得出现在 `Print Assumptions`；策略规则 21 对 `compare_outputs` 的影响沿用 w07 的拆分策略集。

## 10. 第二阶段的第一步（审完 PLAN 后）

1. 写 `REQUEST-INTRINSIC.md`（第 5 节内容）。
2. 目标生成 + 差分测试 + 冻结（三个 kernel）。
3. 用规则工具 v1.21.0 对 impl 与目标做 lowering，确认 0 拒绝；若有拒绝写 `REQUEST-TOOL.md`。
4. 起草 spec / bridge / 比较器 / u8 核心引理，等库补齐后做 AVX2 与 RVV 单元。

## 附：本阶段的核对记录

- 阅读：`E2-COMMON`、`E2-COMMON-ADDENDUM-20261113`、`E2-STARTER-KIT-20261113`、三份 `SUPERVISOR-NOTICE-*`、w07 的 REPORT/spec.c/目标/APPROVAL、E1-COMMON 的相关节、CONDITIONS 中 C-010/C-018/C-017。
- 源码核对命令：对三个 AVX2 源做了 qs8/qu8 的 `diff`、vprelu/vpreluc/vrpreluc 之间的 `diff`；config 行号由 `sed -n 1625,1670p` 和 `grep -n` 取得。
- 库核对：`probe/chk_lib.py`（只读库头文件；`python3 -I` 运行）。
- 没有访问网络。
