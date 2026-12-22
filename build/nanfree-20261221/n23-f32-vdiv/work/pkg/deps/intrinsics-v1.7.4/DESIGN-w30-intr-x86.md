# w30 x86 统一 intrinsic 合同库：设计说明（第一阶段，待监督者审）

状态：**只是设计，没有写库。** 本文给出统一表示、内存形状、NaN 与关系式约定，以及需要监督者裁定的问题。
依据都来自本阶段实测（`REPORT.md` 第 1、3 节，`inventory.json`，`hw/`，`tools/`）。其中“REPORT 3.1/3.2”指报告第 3 节的小节，“重试记录”在报告第 0 节。第二阶段在你审完后才开始。

## 0. 范围与前提

- 参与的已批准包：12 个用到 x86 的包（W02 W06 W07 W08 W09 W10 W12 W15 W16 W21 W24 W27）。W04/W14/W17/W22 只有 NEON+RVV，没有 x86 合同。
- 库的覆盖面：这 12 个包实际用到的全部 x86 内置函数，共 **94 个 intrinsic + 4 个 `qcp_copy___m*` 拷贝辅助**（附录表）。AVX-512 没有被用到，不做。
  在开发的 W13/W19/W25/W26 另外用到 13 个名字（附录末尾），不进正式范围，但设计留出位置。
- 不属于 intrinsic、不进库的：`qcp_assert`（assert 的前端形式）、`unaligned_store_u16/u32`（W12，XNNPACK 有 C 函数体的普通辅助函数，按门禁最低要求第 6 条要么执行原函数体做差分，要么证函数体）、`xnn_reduce_max_f32` 这类组合链（W21 的 `avx_reduce_list` 是多条 intrinsic 的组合）。
- 环境前提（写进每个使用本库的包的 ledger）：x86-64 小端；MXCSR 舍入 RNE、DAZ=0、FTZ=0、异常全部屏蔽（默认值）；编译带 `-mavx2 -mfma`（本库不含 AVX-512/F16C）。
  DAZ/FTZ 打开时 ADD/MUL/DIV/SQRT/MAX/MIN/CMP/FMA 都会把非规格数当 0，本库**不**覆盖这种情况。

## 1. 统一的寄存器表示

一个寄存器值就是一个结构体，只有一个无符号 32 位数组字段 `s`：

```c
typedef struct __m256  { unsigned int s[8]; } __m256;     typedef struct __m256i { unsigned int s[8]; } __m256i;
typedef struct __m128  { unsigned int s[4]; } __m128;     typedef struct __m128i { unsigned int s[4]; } __m128i;
typedef float __m64;   /* _mm_storel_pi / _mm_loadl_pi 的 __m64* 参数当作 float*，两格 */
```

- lane = **32 位比特模式**（Coq 里是 `Z`，取值 `[0, 2^32)`），资源是 `UIntArray::full(v->s, N, lanes)`。float lane 用比特表示，`bits32 / of32` 互转（`of32_bits32` 引理已有）。
  这与 R47 的约定一致（f32 用 `UIntArray`）。本库没有 f64 的 intrinsic，所以暂时不涉及 `UInt64Array`。
- 小端：lane 0 是低地址；字节 k 属于 lane `k/4`，位置 `k mod 4`。
- **为什么选 32 位 lane，而不是 W06 的 64 位 lane**：12 个包里 11 个用 32 位 lane（`__m256i` 为 8 个 `unsigned int`）；只有 W06 用 `UInt64Array`（`__m256i` 为 4 个 `unsigned long long`）。
  float 运算、32 位整数运算和所有 `cast` 在 32 位 lane 下是逐 lane 的，不需要拆包。8/16/64 位元素的运算（`epi8`、`packs`、`srli_epi64`）在 32 位 lane 上拆字节/半字写，这在 W07/W12/W16 里已经做过，差分全部通过（见 REPORT 3.2）。
  W06 的 64 位形式可以由 `to64`/`from64`（相邻两个 32 位 lane 拼成一个 64 位 lane）导出，W06 的 14 个具名函数（含它们在立即数 0..200 上的取值）在我的探针里对硬件的结果一致，所以这个转换对第二阶段只是一条引理。
- 所有寄存器拷贝（`qcp_copy___m128/___m128i/___m256/___m256i`）：共享一份合同，形状和 W10/W02 现有的完全相同（`undef_full(dst->s,N) * full(src->s,N,V)` ⇒ 两边都是 `full(·->s,N,V)`）。它们是规则工具 R31 的辅助，不是 CPU 指令，不做差分，在库里放在“helper”一节。

## 2. 统一的内存形状

现有包里有三种读形状、两种写形状（`inventory.json` 的 `classification`，`REPORT.md` 第 1 节 D 项）。统一选择如下，其余都是它的特例：

**读（load）**：整个数组 + 下标
```
Require p == pointer_offset(b, i, T) && 0 <= i && i + N <= n && <T>Array::full(b, n, L) * UIntArray::undef_full(qcp_r->s, N)
Ensure  <T>Array::full(b, n, L) * UIntArray::full(qcp_r@pre->s, N, <load_fn>(L, i))
```
理由：这是最一般的形式。“恰好 N 个元素”就是 `i = 0, n = N, b = p` 的特例（W02/W09/W10 的 `loadu_ps` 等）；“字节数组 + 字节偏移”就是 T = char（W12/W16）。
W27、W10(`loadu_si256`)、W09(`loadu_si256`)、W21 已经用这种形式通过了 QCP 符号执行。读保留整块数组资源，不拆分数组，这样 kernel 的循环不变式不用在每次 load 前后重新合并。

**写（store）**：从一块未定义内存的头部写 N 个
```
Require N <= m && <T>Array::undef_full(p, m) * UIntArray::full(a->s, N, V)
Ensure  <T>Array::full(p@pre, N, <store_fn>(V)) * <T>Array::undef_full(p@pre + N * sizeof(T), m - N) * UIntArray::full(a@pre->s, N, V)
```
理由：W09/W10/W16 已经用它；“恰好 N 个”（W02/W24/W27/W15）就是 `m = N` 的特例（`undef_full(·, 0)` 是 emp）。

**元素类型变体**：同一个 intrinsic 在不同 kernel 里访问不同元素类型的数组（`loadu_si256` 读 `IntArray`（W02/W09/W10/W15/W24/W27 的掩码表）、读 `UCharArray`（W06/W12 u8）、读 `CharArray`（W12 s8/W07/W16））。QCP 的合同按名字绑定，同一个名字不能同时有多个资源类型，所以库里为这些 intrinsic 提供**按元素类型的变体**：
`loadu_si256@{Int,Char,UChar}`、`loadu_si128@{Char,UChar}`、`storeu_si256/si128/storel_epi64/si64/si32/si16@{Char,UChar}`、`loadl_epi64@{Char,UChar}`，浮点内存 intrinsic 只有 `FloatArray` 一种。
合同头里用宏选择（`#if VEKTO_X86_MEM_<NAME> == INT` …），一个单元只展开一个变体；变体共用同一个具名 Coq 函数，只差数组谓词，以及 Char/UChar 的字节符号（见 4 节）。
→ **监督者需要裁定 D3**：变体机制是否可接受，还是希望规则工具按指针静态类型选不同的合同名。

**其他内存 intrinsic 的细节**
- `maskload_ps`：前置条件 `M == prefix_mask(k) && 0 <= k <= 8` 与 W02/W09/W10 一致，数组只有 k 个元素可读（掩码为 0 的 lane 不读内存，也不产生 fault）。第二阶段再决定是否放宽到任意掩码（要求按掩码选读的元素都在数组内）。
- `storel_pi` / `loadl_pi` / `store_ss`：`__m64*` 用 `FloatArray`，前面已写。W08 用的 `(size_t)p - b` 形式（`InFloatArray/OutFloatArray`）是 W08 为适配自己的 kernel 做的包装，**不进库**；W08 的函数体级等价在交叉核对里证明。

## 3. 合同的写法

函数式、资源前后对应，名字和形参沿用规则工具生成的原型（`qcpo_<intrinsic>`，形参名 `a0 a1 …`），这样门禁里“合同必须与原型逐字相同”不会因为改名失败。
W02/W10/W15/W16/W24/W27 把形参改成 `a b …` 是不必要的差异，统一回到 `a0 a1`。

两类写法：

1. **确定型**（绝大多数）：`Ensure ... UIntArray::full(qcp_r@pre->s, N, <named_fn>(X, Y))`。
2. **NaN 关系型**（只对结果的 NaN lane 不唯一的指令，见 4 节，共 7 个）：
   ```
   Ensure exists R, x86_add_ps_ok(X, Y, R) && UIntArray::full(a0@pre->s, 8, X) * UIntArray::full(a1@pre->s, 8, Y) * UIntArray::full(qcp_r@pre->s, 8, R)
   ```
   `x86_add_ps_ok` 是一个具名 Coq 谓词，逐 lane 把 R 限制在硬件/编译器可能给出的有限集合里（不是松散的 `exists R. True`）。W16 已经用这种形式通过了符号执行和整包证明。
3. **未定义位**（2 个）：`castps128_ps256` 的高 128 位、`_mm_undefined_ps`：`exists T, Zlength(T) == k && ...`，W10/W08 已有，原样保留。

立即数：硬件只接受编译期常量 0..255，所以统一前置条件是 `0 <= imm && imm < 256`（不是 `imm == 1`），语义在这个范围内是全函数（例如 `slli/srli` 的计数 ≥ 位宽给 0，`extractf128` 取 `imm & 1`）。
现有包的前置条件五花八门（`imm == 1`；`0<=a1<=1`；`0<=a1<32`；W09 的 `slli` **完全没有**范围）；统一后它们都是库合同的特例，不需要改 kernel 证明，但交叉核对要说明每个包的前置条件蕴含库的前置条件。

返回标量的 intrinsic（`cvtsi128_si32`、`cvtss_f32`、`extract_epi8`）：`Ensure __return == f(V)`，float 返回写成 `bits32(__return) == ...`，与 W12/W21 一致。

## 4. NaN、舍入与关系式约定（本库最重要的一节）

### 4.1 实测依据（详见 REPORT 3.1）

36 个特殊 binary32 值（±0、±Inf、带/不带 payload 的 qNaN/sNaN、非规格数、最小规格数、最大有限数、±1、±2、…）的全部两两组合（FMA 为全部三元组），在真机上用 gcc 11.4 / clang 20.1.2 的 `-O0/-O2` 各跑一遍：

- `add/sub/mul/div/max/min/sqrt/cmp/and/or/andnot/blendv` 在四种构建下**结果完全一致**。
  NaN 规则与 Intel SDM Vol.1 表 4-7 一致：任一操作数是 NaN → 结果是第一个（源）NaN 操作数的 quiet 版本（SNaN 置 bit22）；没有 NaN 操作数但运算无效（0×Inf、Inf−Inf、0/0、sqrt(负数)）→ 默认 NaN `0xFFC00000`；MAX/MIN 遇 NaN 或双零返回第二个源操作数，原样（不 quiet）。
- **FMA 家族（`fmadd/fmsub/fnmadd`）的 NaN 结果依赖编译器**：同一输入在 gcc `-O0`、gcc `-O2`、clang `-O0`、clang `-O2` 下，两个 NaN 操作数同时存在时谁赢不同（gcc -O2 与 clang -O0 按 a、b、c 的顺序取第一个 NaN；gcc -O0 与 clang -O2 按 b、a、c 的顺序），clang `-O0` 还会翻转 NaN 的符号位（`fmsub` 的 c、`fnmadd` 的 a 先被取反再进 FMA）。
  但所有构建的结果都落在同一个集合里：{ quiet(x), quiet(x) 翻转符号 | x 是 NaN 操作数 }，没有 NaN 操作数而运算无效时恒为 `0xFFC00000`。这个假设在 4 构建 × 46656 三元组 × 3 指令上 100% 成立（`tools/fma_nan_rule.py`）。
- **交换律操作数的 NaN 与编译器上下文有关**：`_mm256_mul_ps(_mm256_loadu_ps(p), b)` 在 gcc/clang `-O2` 下把 load 折进指令并交换了源操作数，两个 NaN 同时存在时结果是 **b** 的 payload，不是 SDM 里“第一个源操作数”（`hw/hw_commute.c`；`-O0` 则相反）。`add_ps/mul_ps`（256 与 128 位）都有这个现象；`sub/div/max/min` 不可交换，没有观察到。

### 4.2 约定

| 类别 | 指令 | 合同形式 |
|---|---|---|
| NaN 关系型 | `add_ps` `mul_ps`（256、128 位），`fmadd_ps` `fmsub_ps` `fnmadd_ps` | `exists R, <op>_ok(X,Y[,W],R)`：非 NaN 的 lane 与结果 NaN 以外的 lane 必须等于确定函数 `l_<op>`（IEEE binary32 RNE）；结果是 NaN 的 lane，`R` 的该 lane ∈ NaN 集合 |
| 确定型（SDM 规则） | `sub_ps` `div_ps`，`sqrt_ps`，`max/min_ps`，`cmp_ps`，`cvtepi32_ps`，所有整数/位运算/移位/打包/洗牌/cast/blendv/内存 | 确定的具名函数，NaN 行为按 SDM（sub/div 用“第一个源 NaN，quiet”规则；max/min 用“第二个源”规则；sqrt 用“quiet 同一个 NaN / 负数给 0xFFC00000”） |

NaN 集合：
- `add/mul`：a、b 都是 NaN → `{quiet(a), quiet(b)}`；只有一个是 NaN → 那个的 quiet 版本；都不是 NaN 而结果是 NaN（无效运算）→ `{0xFFC00000}`。
- `fmadd/fmsub/fnmadd(a,b,c)`：有 NaN 操作数 → `{quiet(x), quiet(x) ^ 0x80000000 | x 是 NaN 操作数}`；否则结果为 NaN 时 `{0xFFC00000}`。（对 `fmadd` 本身没见过符号翻转，但 clang -O0 的 `fmsub/fnmadd` 会，三者统一放宽，理由是 intrinsic 语义不规定。）
- `sub/div` 暂时按确定型处理，因为四种构建里没有看到偏离；若发现偏离（例如编译器把 `x - C` 规范化成 `x + (-C)`），升级为关系型。→ **监督者需要裁定 D1**。

**为什么不能写成一个“选定”的确定函数**：FMA 在 gcc/clang 间对同一输入给出不同比特（这是证据不是推测），任何确定函数都至少对一种编译器不忠实。W02 的 `avx_mul_ps`（“第一个操作数赢”，确定函数）就是这种情形：在 harness 里 bit-exact 通过，但在编译后的 kernel 里可能被交换。
关系型的代价：kernel 证明里 NaN 结果 lane 的比特不能再当作已知值（W16 已证明可行：观察关系是“数值相等或都是 NaN”，不需要比特）。如果某个 kernel 真的依赖 NaN 比特（例如 W09 的 `blendv` 用 NaN 的符号位，其 spec.c 为此加了 `beta` 有限非零的条件），证明会受阻——这正是语义上的真实情况。

### 4.3 关系的 Coq 形式（第二阶段实现）

- `l_<op>`：确定的参考语义（按 SDM，first-source 规则），逐 lane 的 `Z -> Z -> Z`；用来定义 NaN 以外的值，也是差分测试里“没有 NaN 参与时必须逐比特相等”的基准。
- `ok_<op> (a b r : Z) : Prop` 与可判定版本 `okb_<op> : Z -> Z -> Z -> bool`，附 `okb_<op> = true <-> ok_<op>`。差分测试在 Coq 里 `vm_compute` 求 `okb`，不依赖 NaN-类相等。
- 向量级：`R<w>_<op> (X Y R : list Z) : Prop := Zlength R = w /\ forall j, ... ok_<op> ...`。
- `cvtepi32_ps` 的 `fp32_of_Z` 走实数（`fp32_of_real (IZR z)`），`vm_compute` 不能算（本阶段的探针因此挂死过一次，见 REPORT 重试记录）。库里用 W07/W16 已有的 `FpCompute.fp32_of_Z_normalize`（整数上做 RNE 舍入）作为可计算定义，并证明它与 Flocq 的 `fp32_of_Z` 相等。

### 4.4 舍入模式与异常

所有舍入依赖 MXCSR.RC 的指令（add/sub/mul/div/sqrt/fma/cvtepi32_ps）的合同前提是 RC = RNE。异常标志位被设置但不 trap（默认屏蔽），不建模。

## 5. Coq 库的组织（第二阶段）

```
lib/x86/X86Lib.v        lane 函数 l_*、关系 ok_*/okb_*、向量级 v256_*/v128_*/R*_*，长度/Znth 引理；只依赖 QCP 的 FloatLib 与标准库
lib/x86/x86_contracts.h 前端段（typedef、Extern Coq、strategies）+ 每个 intrinsic 一个合同；内存 intrinsic 有按元素类型的变体（宏选择）
lib/x86/difftest/       硬件 harness（gcc/clang，-O0/-O2/-O3，含 load 折叠的上下文）+ Coq 数据生成 + 比较器
lib/x86/xcheck/         交叉核对引理：每个包的每个具名函数 vs 库函数
lib/x86/check.py        `--jobs 32 --run-dir <空目录>`；重新编译、重生成数据并重跑差分、编译全部引理、Print Assumptions；status.json 记录完整命令行
```
命名：lane `l_<stem>`，向量 `v256_<stem>`/`v128_<stem>`，谓词 `ok_<stem>`/`R256_<stem>`，与 W09 的 `xl_/xv_` 等现有名字区分开，避免同名冲突。
每个 intrinsic 只有一个合同；每个 lane 运算只有一个具名函数；字节符号只有 Char/UChar 两个变体（`bytes_s`/`bytes_u`）。

## 6. 差分测试与交叉核对的计划（第二阶段）

- **差分**：用例取各包用例并集（W02/W24/W27 的 SPEC 池、W10 的 pool、W16 的 any32/anyf、W21 的 pool.h）+ 本阶段的 36 个特殊值网格 + 整数边界；浮点用 `okb` 检查。
  编译上下文：gcc 与 clang，`-O0/-O2/-O3`，并加“load 折叠”“操作数交换”“常量传播”三种调用上下文的 harness，关系型指令要在每种上下文里都落在关系内。
  需要真实执行原函数体的辅助函数（门禁第 6 条）只有 `unaligned_store_u16/u32`，不属于本库，在报告里提醒。
- **交叉核对**：见 REPORT 第 4 节的计划。要点：每个包里每个具名 Coq 函数，要么证明等于库函数（逐 lane 的整数/位运算用 `reflexivity`/`lia`/`vm_compute`，浮点用 `Flocq` 性质），要么给出不一致的具体输入并在真机上跑它。接口形状不同的（W06 的 64 位 lane、W08 的 `(size_t)p - b`、W21 的 `idx * sizeof(float)`）只在函数层面证明，另外写文字说明形状对应。
  本阶段的探针已经说明预期结果：整数与洗牌类 179 个“包×函数×立即数”组合全部与硬件一致；浮点的不一致集中在 NaN lane（REPORT 1 节）。

## 6b. 第二阶段落实情况与监督者裁定（01:40Z）

- **裁定 1（寄存器 cell 与 lane 同宽）在 x86 上的落实方式**（监督者已接受）：x86 的 `__m128i/__m256i` 在不同指令里有 8/16/32/64 位元素，没有唯一的“lane 宽度”，所以**统一用 32 位 cell**（`unsigned int s[N]`，值就是比特模式，合同里不做有符号/无符号换算），其他元素宽度由具名 Coq 函数拆开处理（字节：`byte/pk4/s8/sat8`；半字：`half/pk2/s16/sat16`；64 位：`srli_epi64` 等成对处理）。W06 的 `UInt64Array` 形式只作为视图（`X86Lib.split64`），交叉核对引理 `lib (split64 X) = split64 (pkg X)` 说明对应。
- **裁定 4（融合乘加）在 x86 上的前提**（监督者已把它记入 W27 的 APPROVAL）：库里的 `fmadd/fmsub/fnmadd`（FMA3，单次舍入）合同是单独一类，NaN 关系型；**分开的 `_mm256_mul_ps` 与 `_mm256_add_ps`（或 128 位版本）合同是两次舍入**，只有在编译命令行带 **`-ffp-contract=off`** 时才成立。实测（`e2e/REPORT-e2e.md`，W27）：gcc `-O2` 默认的 `-ffp-contract=fast` 会把相邻的 128 位 mul+add/sub 融合成 FMA，使可见输出改变（21,959 例）；clang 默认不跨语句收缩。因此使用 x86 `mul/add/sub` 合同的包必须在 ledger 写入 `-ffp-contract=off` 并由门禁检查编译命令行。库的 `check.py` 对 intrinsic 单条指令的差分不受收缩影响（逐指令测试）。
- **裁定 20（整核端到端 NaN 差分）**：结果保留在 `e2e/REPORT-e2e.md`（W02 无可见差异；W09 在 beta 为符号位 0 的 NaN 时有可见差异，beta 有限非零时无；W27 按 NaN 比特无可见差异，但 gcc -O2 默认收缩有）。用户决定该问题先记录、暂不处理；本库不因此改变合同。
- **D5（Hsz）实测结论**：QCP 对统一结构体形式也不计算 `sizeof`，只在 VC 里留 `sizeof("__m256i") = 32`（`CNotation.sizeof_struct_type` 是 Parameter）。库合同本身不用寄存器结构体的 sizeof，所以只有对 `__m256i*` 做指针算术的 kernel 才需要 Hsz；已批准的 W12 维持不变。
- **裁定 6（通用辅助库）**：`unaligned_store_u16/u32` 在 `lib/common/`（`CommonLib.v`、`common_contracts.h`，按 Char/UChar 数组变体用宏选择）；差分执行 XNNPACK 原函数体。

## 7. 需要监督者裁定的问题

- **D1（最重要）**：NaN 关系型是否接受？推荐：`add/mul/fmadd/fmsub/fnmadd` 用关系型，`sub/div/sqrt/max/min` 用 SDM 确定型并持续监控（见 4.2）。备选：全部确定型（不忠实，已被证据否定）、全部关系型（更保守，kernel 证明负担更重）。
- **D2**：已批准的包里合同对 NaN lane 不忠实（REPORT 1 节 A 类，W07/W08/W09/W10/W27 等）。是“记录并接受 NaN 比特抽象，写进 ledger 前提”，还是“按库的关系型合同返工”？我不改任何包；证据与每个包的 NaN 可达性分析在 REPORT 里。
- **D3**：内存 intrinsic 的元素类型变体机制（2 节）。
- **D4**：是否把在开发包用到的 13 个名字纳入第二阶段范围（它们全是确定型整数/洗牌/移位，工作量小）。
- **D5**：W12 的 `Hsz : sizeof(__m256i) = 32` 公理（用户 11-09 批准）在统一结构体形式下 QCP 能算出 sizeof 吗？第二阶段我会实测；如果能算，这个公理对后续包不再需要。

## 附录 A：库范围表（来自 `inventory.json`，由 `tools/scope_table.py` 生成）

| 内置函数 | 类别 | 使用它的已批准包 |
|---|---|---|
| `qcp_copy___m128` | helper (R31 copy) | W02 W08 W09 W10 W15 W16 W21 W24 W27 |
| `qcp_copy___m128i` | helper (R31 copy) | W06 W07 W09 W12 |
| `qcp_copy___m256` | helper (R31 copy) | W02 W09 W10 W15 W16 W21 W27 |
| `qcp_copy___m256i` | helper (R31 copy) | W06 W09 W12 W16 |
| `_mm256_add_epi32` | exact | W09 |
| `_mm256_add_ps` | RELATION (NaN lanes) | W07 W10 |
| `_mm256_and_ps` | exact | W15 |
| `_mm256_andnot_ps` | exact | W10 |
| `_mm256_blendv_epi8` | exact | W07 |
| `_mm256_blendv_ps` | exact | W02 W07 W09 W10 |
| `_mm256_broadcastsi128_si256` | exact | W06 |
| `_mm256_castps128_ps256` | EXISTS (undefined bits) | W10 |
| `_mm256_castps256_ps128` | exact | W02 W09 W10 W15 W16 W21 W24 W27 |
| `_mm256_castps_si256` | exact | W07 W09 |
| `_mm256_castsi256_ps` | exact | W07 W09 W15 |
| `_mm256_castsi256_si128` | exact | W06 W07 W12 |
| `_mm256_cmp_ps` | exact | W10 |
| `_mm256_cmpgt_epi32` | exact | W07 |
| `_mm256_cvtepi32_ps` | exact | W07 W16 |
| `_mm256_cvtepi8_epi32` | exact | W07 W16 |
| `_mm256_div_ps` | exact (SDM first-source NaN rule) | W10 |
| `_mm256_extractf128_ps` | exact | W02 W09 W10 W15 W16 W21 W24 W27 |
| `_mm256_extracti128_si256` | exact | W07 |
| `_mm256_fmadd_ps` | RELATION (NaN lanes) | W09 W27 |
| `_mm256_fmsub_ps` | RELATION (NaN lanes) | W09 |
| `_mm256_fnmadd_ps` | RELATION (NaN lanes) | W27 |
| `_mm256_insertf128_ps` | exact | W10 |
| `_mm256_load_ps` | memory (exact) | W09 |
| `_mm256_loadu_ps` | memory (exact) | W02 W09 W10 W15 W21 W24 W27 |
| `_mm256_loadu_si256` | memory (exact) | W02 W06 W09 W10 W12 W15 W24 W27 |
| `_mm256_maskload_ps` | memory (exact) | W02 W09 W10 W15 W24 W27 |
| `_mm256_max_epi8` | exact | W12 |
| `_mm256_max_epu8` | exact | W12 |
| `_mm256_max_ps` | exact | W07 W09 W21 |
| `_mm256_min_epi8` | exact | W12 |
| `_mm256_min_epu8` | exact | W12 |
| `_mm256_min_ps` | exact | W07 |
| `_mm256_mul_ps` | RELATION (NaN lanes) | W02 W07 W09 W10 W16 W27 |
| `_mm256_mullo_epi32` | exact | W07 |
| `_mm256_or_ps` | exact | W10 W15 |
| `_mm256_permutevar_ps` | exact | W09 |
| `_mm256_set1_epi32` | exact | W07 W15 W16 |
| `_mm256_set1_epi8` | exact | W06 W12 |
| `_mm256_set1_ps` | exact | W02 W07 W09 W10 W15 W16 W21 |
| `_mm256_setzero_si256` | exact | W07 |
| `_mm256_shuffle_epi8` | exact | W06 |
| `_mm256_slli_epi32` | exact | W09 |
| `_mm256_sqrt_ps` | exact | W24 W27 |
| `_mm256_storeu_ps` | memory (exact) | W02 W09 W10 W15 W16 W24 W27 |
| `_mm256_storeu_si256` | memory (exact) | W06 W12 |
| `_mm256_sub_epi32` | exact | W07 W16 |
| `_mm256_sub_epi8` | exact | W06 |
| `_mm256_sub_ps` | exact (SDM first-source NaN rule) | W09 W10 |
| `_mm256_subs_epi8` | exact | W06 |
| `_mm256_xor_si256` | exact | W06 |
| `_mm_add_ps` | RELATION (NaN lanes) | W08 W27 |
| `_mm_castps_si128` | exact | W10 |
| `_mm_castsi128_ps` | exact | W10 |
| `_mm_cvtsi128_si32` | exact | W12 |
| `_mm_cvtss_f32` | exact | W21 |
| `_mm_extract_epi8` | exact | W06 W07 |
| `_mm_load_si128` | memory (exact) | W06 |
| `_mm_loadl_epi64` | memory (exact) | W16 |
| `_mm_loadl_pi` | memory (exact) | W08 |
| `_mm_loadu_ps` | memory (exact) | W08 W27 |
| `_mm_loadu_si128` | memory (exact) | W06 W07 W12 |
| `_mm_loadu_si64` | memory (exact) | W07 |
| `_mm_max_epi8` | exact | W12 |
| `_mm_max_epu8` | exact | W12 |
| `_mm_max_ps` | exact | W21 |
| `_mm_max_ss` | exact | W21 |
| `_mm_min_epi8` | exact | W12 |
| `_mm_min_epu8` | exact | W12 |
| `_mm_movehdup_ps` | exact | W21 |
| `_mm_movehl_ps` | exact | W02 W08 W09 W10 W15 W16 W21 W24 W27 |
| `_mm_movelh_ps` | exact | W08 |
| `_mm_mul_ps` | RELATION (NaN lanes) | W08 W27 |
| `_mm_packs_epi16` | exact | W07 |
| `_mm_packs_epi32` | exact | W07 |
| `_mm_shuffle_epi8` | exact | W06 |
| `_mm_slli_epi32` | exact | W10 |
| `_mm_srli_epi32` | exact | W06 W07 W12 |
| `_mm_srli_epi64` | exact | W06 W07 W12 |
| `_mm_store_ss` | memory (exact) | W02 W08 W09 W10 W15 W16 W24 W27 |
| `_mm_storel_epi64` | memory (exact) | W06 W12 |
| `_mm_storel_pi` | memory (exact) | W02 W08 W09 W10 W15 W16 W24 W27 |
| `_mm_storeu_ps` | memory (exact) | W02 W08 W09 W10 W15 W16 W24 W27 |
| `_mm_storeu_si128` | memory (exact) | W06 W12 |
| `_mm_storeu_si16` | memory (exact) | W06 W07 |
| `_mm_storeu_si32` | memory (exact) | W06 W07 |
| `_mm_storeu_si64` | memory (exact) | W07 |
| `_mm_sub_epi8` | exact | W06 |
| `_mm_sub_ps` | exact (SDM first-source NaN rule) | W08 W27 |
| `_mm_subs_epi8` | exact | W06 |
| `_mm_undefined_ps` | EXISTS (undefined bits) | W08 |
| `_mm_unpackhi_epi64` | exact | W06 W12 |
| `_mm_unpacklo_ps` | exact | W08 |
| `_mm_xor_si128` | exact | W06 |

在开发中的包额外用到（不属于正式范围）: `_mm256_adds_epi16`, `_mm256_castsi128_si256`, `_mm256_extractf128_si256`, `_mm256_insertf128_si256`, `_mm256_packs_epi32`, `_mm256_set1_epi16`, `_mm256_sra_epi32`, `_mm_adds_epi16`, `_mm_set1_epi64x`, `_mm_set1_epi8`, `_mm_setzero_ps`, `_mm_shuffle_epi32`, `_mm_unpackhi_ps`
