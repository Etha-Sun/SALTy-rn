# NEON 统一 intrinsic 合同库：设计说明（第一阶段，待监督者审）

范围：AArch64 Advanced SIMD（NEON），含 `qcp_copy_*` 拷贝辅助。本文件只做设计，没有写任何库代码。
凡需要监督者或用户裁定的地方标 ⚑，并给出推荐方案，汇总在第 10 节。
清单依据：`inventory.json`（11 个含 NEON 合同的包，76 个不同的 intrinsic、110 个被合同化的名字、173 个包内合同实例）。

## 1. 要保证什么

对库里每个 intrinsic：
1. **一个** C 层合同（出现在一个头文件里），后置条件是"写出的 lane = 某个具名 Coq 函数作用于输入 lane"；
2. **一个**具名 Coq 函数（每个 lane 运算只有一个规范函数），不引入公理，`Print Assumptions` 只出现 STANDARD 白名单里的项；
3. 该 Coq 函数对真实 AArch64 指令做过差分测试（qemu-aarch64 运行 zig cc / clang 20.1.2 编译的 `arm_neon.h` 代码），用例是各包用例的并集加专门构造的特殊值；
4. 每个已批准包里的每个具名函数，要么证明等于库函数，要么给出不一致的输入并在真实指令上执行。

库只描述 **AArch64**（A64）的 NEON。ARMv7 的 NEON 语义不同（始终 flush-to-zero、始终默认 NaN），不在范围内，头文件里用 `#error` 之类的方式拒绝 `__arm__`，ledger 记 `FPCR`/`FPSR` 前提。

## 2. 统一表示

### 2.1 寄存器 = lane 列表，每个 lane 是该位宽的无符号比特模式

| C 类型（128 位 Q） | lane 数 × 位宽 | Coq 值 |
|---|---|---|
| `float32x4_t` `int32x4_t` `uint32x4_t` | 4 × 32 | `list Z`，每个元素 ∈ [0, 2^32) |
| `int16x8_t` `uint16x8_t` | 8 × 16 | 元素 ∈ [0, 2^16) |
| `int8x16_t` `uint8x16_t` | 16 × 8 | 元素 ∈ [0, 2^8) |
| `float64x2_t` `int64x2_t` | 2 × 64 | 元素 ∈ [0, 2^64) |

64 位 D 寄存器（`float32x2_t` `int8x8_t` `uint16x4_t` ……）同样是 lane 列表（2×32、8×8、4×16、1×64），**不**再用一个打包的 `unsigned long long`。

- 浮点 lane 是 **32 位比特模式**（R47/QCP-001 的约定）。`of32 : Z -> fp32`、`bits32 : fp32 -> Z` 是视图函数（与现有包里的同名函数同一定义）。对 NaN，`bits32 (of32 z) = z` 对一切 `z ∈ [0,2^32)` 成立（现有 `LaneBase.v` 已证），所以 payload、符号都不丢。
- 整数 lane 也是无符号比特模式；有符号解释由具名函数完成：`s8 x := if x < 128 then x else x - 256`，`s16`、`s32` 同理。有符号运算写成 `nl_smax8 a b := if s8 a <? s8 b then b else a` 这种形式。
  这样做的理由：同一个寄存器值在 `vreinterpret*`、`vbsl`、`vcltq_s32`（结果是掩码）里被反复换看法，只有一个值域（无符号比特）才不会出现"同一个比特模式在不同包里对应不同的 Z"。现有包里有三种整数表示：有符号 lane（W22 `IntArray`、W12/W17 的 `lane8s`）、无符号 lane（`UIntArray`）、打包 u64（`pack8`），它们之间只差一个 `s8`/`pack` 视图函数（第 8 节）。
- **标量参数和返回值**（`vdupq_n_f32(float)`、`vget_lane_f32`、`vmovq_n_s32(int)`）：`fp32` 或 `Z`；进入 lane 时用 `bits32`/`mod 2^w`。

### 2.2 reinterpret 只有一个定义

`regbits (w : Z) (L : list Z) : Z` 按小端把 lane 拼成一个大整数，`regsplit (w : Z) (n : Z) (B : Z) : list Z` 反向拆开。所有 `vreinterpret*`、`vcombine`（= 拼接）、`vget_low/high`（= 前一半/后一半）、`vext` 都由 `regbits`/`regsplit` 和 `firstn`/`skipn` 定义。现有的 `pack8`、`pack16`、`pack32`、`lane32`、`lane8s`、`lane8u` 都是它的特例（第 8 节会逐个证明）。
> 注意：现有 `pack32` 在 W14/W21 里是"两个 32 位拼成 64 位"，在 W22 里是"四个字节拼成 32 位"，同名不同义；库里不使用 `packN` 这类按结果宽度命名的名字。

### 2.3 具名 Coq 函数的三层

- L1 lane 函数，类型 `Z -> … -> Z`（比特模式进、比特模式出）：`nl_fmul`、`nl_fmax`、`nl_fsqrt`、`nl_smax8`、`nl_sqadd16`、`nl_cvtns32` ……
- L2 寄存器函数，类型 `list Z -> … -> list Z`，用 `ngen n (fun j => f (Znth j X 0) …)` 构造，名字 `n_<intrinsic>`，例如 `n_vmulq_f32`、`n_vqaddq_s16`、`n_vget_high_f32`。合同里直接引用 L2。现有 `NeonLists.v` 的 `ngen`/`Znth_ngen`/`Zlength_ngen` 保留。
- L3 内存窗口函数：`win_get (idx N : Z) (L : list A) : list A`（= `sublist idx (idx+N) L`）、`win_put` 等，见 3.3。
每个 L2 函数配 `Zlength` 引理（长度恒为 lane 数），供符号执行里的 `entailer` 使用。

## 3. C 层合同的形状

### 3.1 出参形式（`qcpo_`），唯一的一种
合同函数一律是 `void qcpo_<intrinsic>(T *qcp_r, const T1 *a, …)`：结果通过 `qcp_r` 写出，向量操作数按 `const T*` 传入并在后置条件里原样归还。这是规则工具 v1.12 起 `--isa neon --preprocessed --config config-neon-xc.json` 生成的形式，也是监督者 11-08 因 QCP 缺陷 B1 规定的形式。
- 现有包里还有两种形式：`qcp_<name>`（操作数按指针，结果按值返回）和按值传参的 `vXXX`（W04/W12/W17/W15 的一部分）。它们**不进库**；交叉核对里把它们当作"形状不同的旧写法"，在函数层面证明等价（第 8 节）。
- 标量结果（`vget_lane_*` 返回 `float`/整数）仍由 `__return` 返回，不涉及结构体，不触发 B1。

### 3.2 寄存器在内存里的形状：一个数组字段 `s`
`typedef struct float32x4_t { unsigned int s[4]; } float32x4_t;`
断言写 `UIntArray::full(r->s, 4, V)` / `UIntArray::undef_full(r->s, 4)`；整数 lane 按位宽用 `UCharArray`、`UShortArray`、`UIntArray`、`UInt64Array`（QCP 的 `ArrayLib.v` 都有）。
- 为什么用数组字段而不是 `s0 … s15` 逐字段：监督者 11-07 已为 x86 裁定数组字段（W07 实测 flat 标量字段的代价近似指数增长；W10 数组字段有整核数据），NEON 保持一致；int8x16 要写 16 个 `store`，逐字段形式不可接受。
- 为什么 cell 取"lane 同宽的无符号类型"：`sizeof(int8x16_t) = 16`、与真实一致；`UIntArray::full` 里的 `Z` 就是 2.1 的比特模式，不需要在合同里做符号换算。⚑1：W22 的 shim 把所有整数向量都放在 `int s[N]` 里（`int8x16_t` 占 64 字节）、值是有符号 lane；若监督者希望保持 W22 的形状，库改成按 cell 的符号性 `IntArray` 也可以，代价是 `vreinterpret`/`vbsl`/`vcltq` 的合同里要带 `s8`/`u8` 换算。
- 其他形状怎样从它导出（第 8 节有对应的引理）：
  - 逐字段 `store(&(x->sK),T,vK)` ⇔ `T::full(x->s, N, [v0;…;vN-1])`（QCP 数组与逐元素的互换，函数层面是列表逐项相等）；
  - 打包 `unsigned long long` 的 D 寄存器：`W = regbits 8 L`（反方向 `L = regsplit 8 8 W`）；
  - `float` 类型字段：`of32 (Znth j L 0)`；
  - W22 的有符号 `int` cell：`s8 (Znth j L 0)`。

### 3.3 与内存交互的 intrinsic（`vld1*`、`vst1*`）：一种一般形式
**载入**（`vld1q_f32` 等）：
```
void qcpo_vld1q_f32(float32x4_t *qcp_r, const float *p)
/*@ With (base n idx : Z) (L : list fp32)
    Require 0 <= idx && idx + 4 <= n && p == pointer_offset(base, idx, float)
            && FloatArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure  FloatArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 4, n_vld1q_f32(win_get(idx, 4, L))) */
```
**存出**（`vst1q_f32` 等）：
```
void qcpo_vst1q_f32(float *p, const float32x4_t *a)
/*@ With (m : Z) (V : list Z)
    Require 4 <= m && FloatArray::undef_full(p, m) * UIntArray::full(a->s, 4, V)
    Ensure  FloatArray::full(p@pre, 4, n_vst1q_f32(V)) * FloatArray::undef_full(p@pre + 4, m - 4) * UIntArray::full(a@pre->s, 4, V) */
```
选这一种的理由：
- **一般→特殊用实例化就能得到，反方向不行。** 载入取 `base := p, idx := 0, n := 4` 得到 W02/W22/W24 的"恰好 4 个"形式；存出取 `m := 4`（需要 `undef_full(p+4, 0)` 与 `emp` 互相推出；这条 QCP 引理我还没有确认其名字和位置，第二阶段先核对）得到同样的"恰好 4 个"形式。反过来，从"恰好 4 个"推"base+偏移"要在调用点做数组切分，那是 kernel 证明里的事，库里做不了。
- 与 W14/W21/W27（载入）、W12/W16（存出）已通过整核符号执行的形式相同，不引入新的验证风险。
- 存出只覆盖"目标区域在调用前是未定义"（输出缓冲区）的情形，这与 XNNPACK 所有被验 kernel 一致（输出不读）。原地改写（`output == input`）已被 C-018 排除；若以后需要，再加一个"目标区域已有值"的变体，不改现有合同。
- lane 立即数（`vget_lane_*`、`vst1_lane_*`、`vext_*`）：合同写完整范围 `0 <= lane < n`，**不**写 `lane == 0`；差分测试覆盖所有 lane。

### 3.4 拷贝辅助
`qcp_copy_float32x4_t(dst, src)` 等是 C 结构体赋值（规则工具为避开 B1 生成），不是指令。合同：`UIntArray::undef_full(dst->s, N) * UIntArray::full(src->s, N, V)` ⇒ 两者都 `full(…, N, V)`。库按 2.1 的表对每个寄存器类型各给一个（`qcp_copy_<type>`）。它有 C 函数体（赋值），差分测试按 COMMON-RULES 门禁第 6 条执行原函数体。

## 4. 文件布局（第二阶段交付）

```
lib/neon/
  neon_contracts.h        一个合同头文件：每个 intrinsic 一个 qcpo_ 合同 + 拷贝辅助
  NeonLib.v               一个 Coq 模型：L1/L2/L3，不含引理以外的东西，无公理
  NeonLib_facts.v         Zlength 引理、Znth 引理（供 kernel 证明使用）
  difftest/neon_dt.c      差分测试 harness（真实 intrinsic，qemu-aarch64）
  difftest/gen_data.py    运行 harness，生成 Coq 数据文件
  difftest/DiffCheck.v    用 vm_compute 逐项核对库函数
crosscheck/<pkg>/*.v      每包一个文件，逐个具名函数的等价引理或反例
check.py                  --jobs 32 --run-dir <空目录>；status.json 记完整命令行
```
库 `NeonLib.v` 依赖的只有 Coq 标准库、`SimpleC.SL.FloatLib`/`SeparationLogic`、`AUXLib.ListLib`、`compcert.lib.Integers`（与现有包相同），不依赖任何一个 kernel 包。

## 5. 浮点语义与 NaN 约定

### 5.1 环境前提（写进库的头部注释和 ledger 模板）
AArch64；`FPCR.RMode = RN`、`FZ = 0`、`DN = 0`、`AH = 0`（QEMU 用户态默认值，harness 启动时读 `FPCR` 并断言为 0）。FPSR 的累积标志不被任何合同使用。
> AArch64 的 ASIMD 浮点指令直接受 FPCR 控制（FZ、DN、RMode 都生效）；这一点不同于 AArch32 的 NEON。

### 5.2 lane 函数是"硬件真实行为"，按 Arm ARM 的伪代码写
- 二元运算（`FMUL`、`FADD`、`FSUB`、`FMAX`、`FMIN`）：先走 `FPProcessNaNs`：x 是 signaling NaN → 返回 `quiet(x)`；否则 y 是 signaling NaN → `quiet(y)`；否则 x 是 quiet NaN → `x`；否则 y 是 quiet NaN → `y`。`quiet(z) = z | 0x00400000`，payload 和符号保留。
  都不是 NaN 时：无效运算（`inf*0`、`inf-inf` 等）→ 默认 NaN `0x7FC00000`（符号位为 0）；否则 IEEE 结果（`FMAX` 中 +0 大于 −0）。
- 一元运算：`FSQRT`（NaN → quiet(x)；负的非零数 → 默认 NaN；否则 `Bsqrt`）；`FABS`/`FNEG` 只改符号位，不碰 NaN；`FCVTNS`：NaN → 0，±∞ 和越界饱和到 `INT32_MAX`/`INT32_MIN`，其余按 RN 舍入；`SCVTF`：按 RN。
- 实现方式：lane 函数写在比特模式上（`Z -> Z -> Z`），内部用 `fp32_mul` 等 FloatLib 运算只处理"结果非 NaN"的分支，NaN 分支由上面的规则给出。**不**直接使用 `fp32_mul` 的 NaN 结果：QCP 的 `fp32_mul` 对任何 NaN 结果都返回固定的 `0x7F800001`（`FloatLib.fp32_nan`，payload 1、符号 0，已在 Coq 里 `Eval` 验证：`bits_of_fp32 (fp32_mul fp32_nan 1.0) = 2139095041`），这个值是 signaling NaN，硬件从不产生。现有包 W22、W27 就是这样用的（见 REPORT 第 1 节 S1-1、S1-2）。
- 在"结果非 NaN"时，库证明 `nl_fmul x y = bits32 (fp32_mul (of32 x) (of32 y))`（引理 `nl_fmul_nonnan`），使得现有的数值层证明（用 `fp32_mul`）可以直接换用。

### 5.3 编译器可能交换可交换运算的操作数 ⚑3
实测（`probe/mulnan.c`，zig cc / clang 20.1.2，`-O2`，aarch64）：对 `vmulq_f32(a, b)`，在两个参数形参顺序不同的函数里，clang 生成 `fmul v0.4s, v0.4s, v1.4s`，等价于**交换了源操作数**；两个操作数都是 quiet NaN 时 `x=7fc00001, y=7fc00002` 得到 `7fc00001` 或 `7fc00002`，取决于编译器的选择（见 `logs/probe-vmulq-nan.txt`）。因此"x 是第一源操作数"的确定性函数对**C 层 intrinsic**不忠实，只对指令忠实。现有包 W02、W15 的合同属于这种。
推荐约定：对 C 层可交换的二元浮点运算（`vmulq`、`vaddq`、`vmlaq` 里的乘法和加法），库提供
- 硬件函数 `nl_fmul x y`（给指令层使用，差分测试用内联汇编固定操作数顺序）；
- C 层合同的后置条件用**紧的两值关系**：`nl_fmul_c x y r := r = nl_fmul x y ∨ r = nl_fmul y x`，在合同里写成 `exists R, n_vmulq_f32_rel(X, Y, R) && UIntArray::full(r->s, 4, R)`，并在注释里给出依据（本节的实测）。W15/W16 已批准的包里就是这种存在量词形式（W16 的 `n_mul_ok` 更松：只要求"等于或都是 NaN"）。
- 与"不能写松散存在量词"的规则不冲突：关系是紧的（至多两个值，非 NaN 时唯一），不是 `exists r, True`。
不可交换的运算（`vsubq`、`vpmax`、`vmax`……）暂用确定性合同；`vmaxq_f32` 在一次编译里没有观察到交换（`logs/probe-vmaxq-nan.txt`），第二阶段用更多编译选项（O0–O3）和多种寄存器压力验证，若出现交换则同样改成关系。

### 5.4 融合乘加 ⚑4
`vmlaq_f32(a,b,c)` 在 clang 默认 `-ffp-contract=on` 下编译成 `FMLA`（单次舍入），在 `-ffp-contract=off` 下是 `FMUL; FADD`（两次舍入）；实测见 `logs/probe-vmlaq-default-flags.txt`（`0x33800000`）与 `logs/probe-vmlaq-fp-contract-off.txt`（`0x00000000`）。XNNPACK 的 CMake 只在 `CMAKE_CXX_COMPILER_ID STREQUAL "GNU"`（即 GCC）时才加 `-ffp-contract=off`（`benchmark/XNNPACK/CMakeLists.txt:382-388`）；用 clang 构建（Android NDK、Apple 等）没有这个标志，默认 `on`，`vmlaq_f32` 会被融合成 `FMLA`。所以 W27 合同的前提 `-ffp-contract=off` 只对 GCC 构建成立，对 clang 构建不成立。库里分开：
- `vmlaq_f32` / `vmlsq_f32`：两次舍入，**前提** `-ffp-contract=off` 记在合同头注释和 ledger 模板里（编译标志由门禁检查）；
- `vfmaq_f32` / `vfmsq_f32`：单次舍入（`FMLA`/`FMLS`），无编译标志依赖。
`xnn_fmadd_f32` 之类（`f32-neon.h` 用 `vfmaq_f32`）因此不依赖这个前提。

### 5.5 观察关系
库的语义是 bit-exact（或上面的紧关系）。kernel 层的观察关系仍是"数值相等，或两边都是 NaN"，这是 spec 的事，库不放宽任何东西。

## 6. 命名
- 合同函数 `qcpo_<intrinsic>`（与规则工具生成的名字一致）；
- 寄存器函数 `n_<intrinsic>`；lane 函数 `nl_<op>`；谓词/视图 `s8`、`s16`、`s32`、`u8`……；
- 绝不使用 `pack8`/`pack32` 之类的名字（现有包里它们的含义不一致）。

## 7. 范围
首版覆盖 76 个已出现的 intrinsic（`inventory.json` 里 `functions[].base_intrinsic`），不多不少；以后新的 kernel 需要新的 intrinsic 时按同样的模板加。

## 8. 交叉核对的方法（第二阶段）
对每个包里每个具名 Coq 函数 `F`：
1. 找到库里对应的函数 `G` 和视图函数 `V`（把包的表示换算到库的表示：`regbits/regsplit`、`s8`、`of32`、`firstn/skipn` 等）；
2. 证明 `∀ 输入, V (F 输入) = G (V 输入)`（Coq 引理，编译通过）；关系式写成 `F_rel ⊆ G_rel` 或相等；
3. 证明不了时，用 `Compute` 找出具体反例输入，再用真实指令（qemu-aarch64）执行该输入，判定哪一方忠实于硬件；
4. 形状不同的写一段说明（本文件第 3 节的映射表）。
已知的需要特别处理的：
- `neon_mul_ps`（W02）= 库函数；`neon_mul_ps`（W27）≠ 库函数（NaN 分支），给出反例并用真实指令执行；
- `neon_vmulq_f32`（W22）同理；`n_mul_ok`（W16）⊇ 库的关系（W16 更松，安全）；
- `nan_bits`/`snan_bits`/`quiet_nan`（W02 与 W15 各自定义）应当相等，证明；
- `pack32`（W14/W21）= `regbits 32` 的两 lane 情形；`pack32`（W22）= `regbits 8` 的四 lane 情形，分别证明。

## 9. 差分测试与门禁（第二阶段）
- harness 对库里每个 `n_*` 函数生成：各包用例的并集（从各包 harness 与数据抽取）+ 特殊值：signaling/quiet NaN（含 payload、负号）、±Inf、±0、次正规数、最大/最小有限数、整数边界（−128/127、0/255、INT_MIN/INT_MAX、饱和边界）、所有 lane 立即数；
- 每个函数用 O0 和 O2 各编译一次；二元浮点运算还要在"形参顺序交换"的包装函数里各跑一次，核对紧关系；
- 数据由 `check.py` 在每次运行里重新生成，不比对旧输出的哈希；
- `check.py`：`--jobs 32 --run-dir <空目录>`，`status.json` 记完整命令行；步骤：编译 `NeonLib.v`；跑 harness；编译数据与核对文件；编译全部交叉核对引理；对每个最终引理跑 `Print Assumptions`，只允许 STANDARD 白名单里的公理，出现 `addr_of_arrow_field_inv` 一律失败；
- 有 C 函数体的辅助函数（`qcp_copy_*`、`unaligned_store_*`）的差分测试执行原函数体。

## 10. 需要监督者裁定的问题（均给出推荐）

| # | 问题 | 推荐 | 备选 |
|---|---|---|---|
| ⚑1 | 整数寄存器的 cell 类型 | 与 lane 同宽的无符号类型（`unsigned char s[16]` 等），值是比特模式 | 沿用 W22 的有符号 `int s[N]`（合同里多一层 `s8`/`u8`） |
| ⚑2 | 载入/存出的内存形状 | base+偏移的一般形式（载入）、`m>=N` 的 undef 前缀形式（存出）；恰好 N 个是特例 | 只保留恰好 N 个（调用点要切分数组） |
| ⚑3 | 可交换二元浮点运算的 C 层合同 | 紧的两值关系（`exists R`，依据：clang 会交换操作数，已实测） | 确定性函数 + 前提"编译器保持操作数顺序"（实测不成立） |
| ⚑4 | `vmlaq`/`vmlsq` 的两次舍入合同 | 保留，前提 `-ffp-contract=off` 由门禁检查；另加 `vfmaq`/`vfmsq` 单次舍入 | 只给融合版本 |
| ⚑5 | D 寄存器表示 | lane 列表（与 Q 一致），打包 u64 仅作视图 | 保留打包 u64（W04/W12/W14/W17 现状） |
| ⚑6 | `unaligned_store_u16/u32`（XNNPACK 的 ISA 无关 C 辅助函数，W12 出现） | 不归 NEON 库；归 x86 库（w30）或单列"通用辅助"库；我在清单里记录 | 放进 NEON 库 |
| ⚑7 | 库的范围 | 首版 76 个已用 intrinsic | 先加入 `vaddq`/`vsubq`/`vfmaq`/`vminq_f32` 等计划内 kernel 会用的 |
| ⚑8 | 规则工具与 shim 头 | 库提供 `arm_neon.h` shim 的类型定义草案（数组字段、无符号 cell）；shim 与规则工具配置的修改不在本 worker 范围，需监督者安排 | — |

## 11. v1.4：`vld1q_f32` 允许窗口里有未定义的 cell（与 R47 同类的建模假设）
**动机（c05 maxpool）：** kernel 首轮只写 `out[0]`，之后一轮 `vld1q_f32` 读 `out[0..3]`，最后也只写回 `out[0]`；`out[1..3]` 从未被写过，旧合同要求 4 个 cell 全部已定义（`FloatArray::full`），QCP 报 "Cannot derive the precondition of function qcpo_vld1q_f32"。
**新合同（监督者 11-11 裁定）：** 数组由"前 `m` 个 cell 已定义 + 后 `u` 个 cell 未定义"两段资源描述，`n = m + u`，窗口 `idx..idx+3` 在数组内：
```
With (base n m u idx : Z) (L : list fp32)
Require 0 <= idx && idx + 4 <= n && 0 <= m && 0 <= u && n == m + u && p == pointer_offset(base, idx, float)
        && FloatArray::full(base, m, L) * FloatArray::undef_full(pointer_offset(base, m, float), u) * UIntArray::undef_full(qcp_r->s, 4)
Ensure  exists (R : list Z), n_vld1q_f32_part_rel(idx, m, L, R)
        && FloatArray::full(base, m, L) * FloatArray::undef_full(pointer_offset(base, m, float), u) * UIntArray::full(qcp_r@pre->s, 4, R)
```
`n_vld1q_f32_part_rel idx m L R`：`Zlength R = 4`，每个 lane 是 32 位模式；`idx + j < m` 的 lane 等于 `bits32 (Znth (idx+j) L)`，其余 lane 只受"是某个 32 位模式"的约束。资源原样归还（已定义的仍是 full，未定义的仍是 undef）。
**适用范围与假设：** 只覆盖"前缀已定义、后缀未定义"（输出缓冲区从左往右写入）这一种形状；中间有洞、或未定义段在已定义段之前的情形不在本合同内。读取未定义 cell 得到"某个值"是与 R47 同类的建模假设（C 层是未初始化读取；真实硬件读到内存里的某个字节模式。差分测试在随机内容的缓冲区上验证"已定义 lane 逐比特相等、未定义 lane 只要是某个 32 位模式"这一用法）。库不对未定义 lane 的值做任何推断，调用者不得依赖它（也不能补成零）。
**向后兼容：** 旧合同是 `m = n, u = 0` 的特例。(1) 纯部分：`NeonLibFacts.v` 的 `ld1q_part_implies_old`（新后置 ⇒ `R = n_vld1q_f32 (win_get idx 4 L)`）和 `old_implies_ld1q_part`（反方向，新关系非空）已证；(2) 空间部分：旧调用者手里是 `FloatArray::full(base, n, L)`，需要 `emp ⊢ FloatArray::undef_full(_, 0)`——QCP 自带的 `FloatArray.undef_full_empty` 保证它成立，但 QCP 默认没有对应的 FloatArray 策略规则（UIntArray/IntArray 有）。库提供 `strategies/neon_array.strategies`（一条规则，`n == 0` 时擦掉 `undef_full`）和已编译的可靠性证明 `neon_array_strategy_proof.v`；`check.py` 的合同步骤里 QCP 对一个"旧形态调用者"（`t_vld1q_f32_oldform`：持有旧资源，期望旧后置，`where m = n, u = 0`）完成符号执行。调用者的 `where` 要多绑定 `m`、`u`。

## 12. v1.5：`vld1q_u32` 同样推广（c07 argmaxpool，监督者 11-11 16:12Z）
与 §11 同形：`UIntArray::full(base, m, L) * UIntArray::undef_full(pointer_offset(base, m, unsigned int), u)`，`L : list Z`，后置 `exists R, n_vld1q_u32_part_rel(idx, m, L, R)`；`idx+j < m` 的 lane = `w32 (Znth (idx+j) L 0)`，其余只是某个 32 位模式。假设、适用范围（前缀已定义、后缀未定义）与 §11 相同（R47 同类）。向后兼容引理 `ld1q_u32_part_lane / _implies_old / old_implies_ld1q_u32_part`；策略规则 2（`UIntArray::undef_full(_, 0)` 擦除，证明用 `UIntArray.undef_full_empty`）；旧形态调用者 `t_vld1q_u32_oldform`；差分伪算子 `vld1q_u32_part`。c07 的"尾部读旧输出/旧索引"属于这一形状（首项已写、后三项未写）。其余合同不变。

## 13. v1.6：`vld1q_f32` / `vld1q_u32` 逐 cell 定义状态（取代 §11、§12 的合同形状；§11/§12 的形状作为特例保留）
窗口资源改为 QCP 自带的 `Array::mixed_full(base, n, S)`，`S : list (option T)`；Some lane 返回精确比特，None lane 任意 32 位模式（R47 同类假设，不得依赖其值），资源逐 cell 原样归还。全已定义形态 = `S = some_all L`，v1.4 前缀形态 = `S = some_pre L u`；纯关系层的等价引理和空间层的 QCP 策略规则（3–10，带可靠性证明）见 REPORT 0000 节。适用范围：任意 cell 级洞形状；但具体资源（分段 full/undef）到 `mixed_full` 的任意合并由调用者用 QCP 库引理完成，库只提供全已定义和前缀两种形态的自动转换。
