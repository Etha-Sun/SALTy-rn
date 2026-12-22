# w32 统一 intrinsic 合同库（RVV + HVX）设计说明（第一阶段，待监督者审）

状态：**只是设计，没有写规范库**。依据：`inventory.json`（10 个含 RVV/HVX 合同的已批准包，145 条合同，107 个函数名）和 REPORT.md 第 1 节的不一致清单。
下面每个选择都写了理由，并给出被否决的备选。需要监督者裁定的点集中在第 8 节（D1–D7），每条附推荐。

## 0. 范围与产物

- RVV：`__riscv_vsetvl_*`、所有 `qcp_p_*`（工具生成的指针形式）、寄存器结构体的拷贝合同 `qcp_p_copy_v*_t`。VLEN 128/256/512 参数化。
- HVX（128 字节模式，`__HVX_ARCH__ 66`，`__HVX_LENGTH__ 128`）：`qcp_p_copy_HVX_Vector`、访存、`vror`、`vshuff`、`lo`、`vlut32/vlut32or`，以及 W15 的 32 位 lane 操作 `vsplat/vand/vor/vstu_variable` 背后的真实 intrinsic。
- 不含：`xnn_*` wrapper（用户 11-07 方案 b；W15 的 7 个 `qcp_p_xnn_*` 合同不进库，见 REPORT 3.4）；`qcp_assert`（不是指令，所有包相同，放在公共头里）。
- 交付形态（第二阶段）：
  - `lib/rvv/rvv_types.h.in`、`lib/rvv/rvv_contracts.h.in`（模板）+ `lib/rvv/instantiate.py`（按 VLEN 生成 3 个头文件，确定性）；
  - `lib/rvv/RvvModel.v`（Coq 模型，与 VLEN 无关）；
  - `lib/hvx/hvx_types.h`、`lib/hvx/hvx_contracts.h`、`lib/hvx/HvxModel.v`；
  - `lib/*/difftest/`、`lib/check.py`（重编译、重跑差分、重跑交叉核对引理，`--jobs 32 --run-dir <空目录>`，状态写入 status.json，不带 `--update*`）。

## 1. 统一表示

### 1.1 寄存器 = 带一个数组字段 `s` 的结构体，按指针传递
沿用规则工具的指针形式（所有 10 个包都是这样，没有分歧）。合同名就是工具生成的名字 `qcp_p_<intrinsic>`，库不改名。

### 1.2 lane 的元素类型（字段 `s` 的 C 类型）
**规则：字段元素类型 = 内建函数类型的 C 元素类型；浮点用同宽无符号（比特 lane，QCP-001 / R47）。** 掩码单独一类。

| RVV 类型 | 字段 | QCP 谓词 | Coq lane 值域 |
|---|---|---|---|
| `vint8*` / `vuint8*` | `signed char` / `unsigned char` | `CharArray` / `UCharArray` | [-128,127] / [0,255] |
| `vint16*` / `vuint16*` | `short` / `unsigned short` | `ShortArray` / `UShortArray` | 同理 |
| `vint32*` / `vuint32*` | `int` / `unsigned int` | `IntArray` / `UIntArray` | [-2^31,2^31) / [0,2^32) |
| `vfloat32*` | `unsigned int` | `UIntArray` | 比特模式 [0,2^32) |
| `vfloat64*`（预留） | `unsigned long long` | `UInt64Array` | 比特模式 |
| `vboolN*` | `unsigned char` | `UCharArray` | 每个元素一个 lane，值 0/1 |

理由：
- 现状里 `vint32m2_t` 在 W09 是 `IntArray`，在 W10/W22 是 `UIntArray`（有符号运算在消费方套 `s32`）；`vint8*` 在 W04/W06/W07/W17 一致是 `CharArray/UCharArray`；W07 把 `vfloat32m4_t` 记成 `IntArray`（有符号 32 位模式），W09/W10/W22/W14/W08 记成 `UIntArray`。W22 还把 `vint8mf2_t`、`vint16m1_t` 都记成 `unsigned int s[N]`（32 位容器里装 8/16 位值，值域靠 `vncvt8_list` 的 `mod 256` 维持）。这是**同一寄存器的多种 lane 视图**（typedef 证据：`inventory.json` 的 `register_typedefs_by_package`，含文件和行号），不统一就无法让一个合同被所有包使用。
- 选"C 元素类型"，是因为标量出参（`vmv_x_s` 返回 `signed char`、`vfmv_f_s` 返回 `float`）和 `vreinterpret` 的前后类型都自然对上，不需要在合同里额外写符号转换。
- 浮点用无符号比特 lane，是 R47 约定，也是唯一能让 NaN 符号、payload 在合同里可见的表示。
- 掩码：现状有 `IntArray`（W09）、`UIntArray`（W10）、`CharArray`（W07）。选 `unsigned char`、值 0/1，是最小且语义最贴近"一个比特"。消费方（`vmerge`）按 `M[j] != 0` 判断，生产方（`vmflt/vmslt`）只产生 0/1；在 Coq 里提供 `is_mask`。
- 类型定义（`typedef struct vint8m8_t { signed char s[N]; } ...`）由库的 `rvv_types.h` 统一提供，**不再由各包的 frontend 自己写**（D4）。

### 1.3 Coq 一侧：lane 函数在 `Z` 上，位模式是唯一的浮点表示
- 每条指令的 lane 语义是一个具名 Coq 函数，输入输出都是对应数组元素域里的 `Z`。例：`rv_vfmul_f32 (a b : Z) : Z`、`rv_vsll_u32 (a sh : Z) : Z`、`rv_vmslt_i32 (a x : Z) : Z`（返回 0/1）。
- 浮点：函数在内部用 `fp32_of_bits` / `bits_of_fp32` 转 Flocq `binary32`，对外只暴露 `Z`。**不再使用 `FVec::full(…, list fp32)` 视图**（W09）：它依赖 QCP FloatLib 的 `fp32_add/mul/...`，而 FloatLib 的 NaN 固定为 `0x7f800001`（见 REPORT 1.A1）。标量浮点实参（`float qcp_a1`，在 QCP 里是 `fp32`）用 `bits_of_fp32` 进入。
- 寄存器级（list 级）函数：`rv_<op>_list (vl : Z) (A B : list Z) : list Z`，长度恰为 `vl`（`vl` 不超过各列表长度时）。统一用一个 `vgen vl (fun j => f (Znth j A 0) …)`；`vmap1/2/3` 只是它的特例，全库只有一份。
- 整寄存器操作（`vreinterpret`、拷贝、`vsll` 等不含尾部的操作）没有 `vl`，返回整列表。
- 具名函数命名：`rv_<助记符>_<元素类型>[_vx|_vf|_vv]` 为 lane 级，`…_list` 为 list 级。W09 的 `vfmul_vf` / W10 的 `vfmul_vf_list` / W22 的 `vfmul_vf_list` 在库里都对应同一个 `rv_vfmul_vf_f32_list`（命名差异的交叉引理在第二阶段写，不要求包改名）。

### 1.4 尾部（tail）和掩码策略
- RVV 1.0 的尾部是 tail-agnostic：**每个元素保持原值或全 1，由实现选**。库统一写成"存在尾部列表 T，长度 N−vl"：
  `Ensure exists T, Zlength(T) == N - vl && … full(r->s, N, app(rv_op_list(vl, …), T))`。
  这是 COMMON-RULES 里"不能写存在量词式的松散后置条件"的**唯一例外**：被存在量化的只是硬件本来就允许任意值的尾部元素，活跃 lane 仍由具名函数确定。
- `_tu`（尾部不变）内建：返回整列表，尾部取自 `maskedoff` 操作数（W04/W14/W17 的 `vmax_tu`/`vfmax_tu`）。W04 等的合同要求 `qcp_a0 == qcp_a1`（原地累加用法）——保持这个限制，见 D6。
- 带 mask 的 `_m` 变体：现有 10 个包都没有用，第二阶段不写；留表项，需要时由 vm 操作数加 `M`、掩码关闭的 lane 作为 mask-agnostic（也写成 ∃）。

### 1.5 `vsetvl`
- 一个合同：`Require 0 < avl && emp`，`Ensure vsetvl_rel(N, avl@pre, __return) && 1 <= __return && __return <= avl@pre && __return <= N && emp`。
- `vsetvl_rel` 与 10 个包里的定义逐字相同（三段式：`avl ≤ N ⇒ vl = avl`；`N < avl < 2N ⇒ ⌈avl/2⌉ ≤ vl ≤ N`；`avl ≥ 2N ⇒ vl = N`）。
- 去掉 `avl <= INT64_MAX`（W04/W06/W07/W08/W09/W17 有，W10/W14/W22 没有）：硬件对 `avl ≥ 2^63` 的结果是 `vl = N`，关系式本来就覆盖；这样所有现有调用点仍可用（合同变弱了，只减少义务）。
- `N` 按 (SEW, LMUL) 算：`N = LMUL·VLEN/SEW`（分数 LMUL 同理）。现有 `@N@/@L@/@VLENB@/@N8@` 占位符在库里统一成按类型的占位符，由 `instantiate.py` 代入。
- W14 的确定性版本（`With (vf : Z -> Z)`、`vsl_ok`）与关系式合同冲突，见 D7。

### 1.6 浮点语义（硬件真实行为，RVV）
- 舍入：环境前提 `frm = RNE`（ledger 记录）。`vfcvt.x.f.v` 用动态舍入，同样取 RNE。
- **NaN：RISC-V 所有产生 NaN 的浮点运算返回规范 NaN `0x7fc00000`，不传播 payload、不保留符号**（RISC-V F 扩展"NaN generation and propagation"；本 worker 在 QEMU 7.2 / 11.1.3、VLEN 128/256/512 上实测，见 `logs/probe-nan-rvv.txt`：`inf*0`、`inf+(-inf)`、`0/0`、`qNaN(payload)*1`、`fmacc` 全部给 `7fc00000`）。库里的 `rv_f32_add/sub/mul/div/fma` 用 Flocq 的 `Bplus/Bminus/Bmult/Bdiv/Bfma`，NaN 选择函数固定为 `0x7fc00000`（W09 的 `rv_nan` 做法）。
- `vfmax/vfmin`（maximumNumber/minimumNumber）：只有一个操作数是 NaN 时返回另一个；两个都是 NaN 时返回规范 NaN；`max(−0,+0)=+0`，`min(−0,+0)=−0`。W22/W14 的实现符合；W07 的 `rvv_fmax/fmin`（两者皆 NaN 返回 `fp32_nan = 0x7f800001`）不符合。
- 浮点异常标志（fflags）：不建模（合同里没有 CSR 状态），ledger 写明；没有包观察它。
- 规则：比较（`vmflt` 等）NaN 时为假；`vfmerge/vmerge/vreinterpret/vfmv` 是比特搬运，NaN payload 原样保留。
- 无 FTZ/DAZ 前提（RISC-V 没有这类模式）。
- **全部 RVV 浮点/整数 lane 语义都是确定函数**；真正的非确定只有两处：尾部（∃T）和 `vsetvl`（关系）。因此不需要"关系式 lane 语义"，除非以后加入 `vfredusum`（归约顺序未规定）。

### 1.7 内存形状
三种现存形状：
- (A) 恰好 N：`Array::full(p, vl, X)`（W09 的 `vle32`/`vse32`）；
- (B) 更大数组的前缀：`Array::full(p, n, L)` 且 `vl ≤ n`（W04/W06/W07/W10/W14/W17/W22 的 load；W06/W10/W22 的 store 用 `undef_full(p, m)` 加余量）；
- (C) 基址+偏移：`Array::full(b, m, F)` 且 `p = b + 4k`，结果用 `vle_lanes(vl, k, F)` 表示（W08）。

**选 (B)。** 理由：
1. 有 RVV 一侧 QCP 证明的 9 个包里，7 个（W04/W06/W07/W10/W14/W17/W22）用 (B)，W08 用 (C)，W09 用 (A)（其 `contracts.h.in` sha256 `5fc8a9ff…` 进了 run-final7 的 QCP 证明）。(A) 是 (B) 取 `n = vl`；W09 的调用点换成 (B) 后是否还能被 QCP 接受**没有验证**（本 worker 不改包），只做函数级交叉核对。
2. (C) 可以从 (B) 导出：调用者把 `full(b, m, F)` 用 QCP 的数组切分策略拆成 `full(b, k, …) * full(p, m−k, sublist k m F)` 再调用 (B)；对应的 Coq 引理 `vle_lanes vl k F = rv_vle32_list vl (sublist k m F)` 在第二阶段写（交叉核对 W08 的函数）。
3. (B) 把"vl 不超过缓冲区长度"放在合同的 Require 里（`vl ≤ n`），和硬件"越界读是未定义"一致。

Store：**选 undef 形式**（W06/W10/W22）：`Require Array::undef_full(p, m) && vl ≤ m`，`Ensure Array::full(p, vl, rv_vse_list(vl, V)) * Array::undef_full(p + vl*sizeof(T), m − vl)`。W07/W08 的"覆盖写"形式（`full → full`，保留尾部旧值）可以在它们的 kernel 里（每个输出字节最终都被写）等价地推出。保留尾部旧值的需求是否真实存在，见 D1。

字节序：`vle32/vse32` 的 lane j 是内存里第 j 个 float 的 32 位模式（小端）；`vle8/vse8` 是字节；不涉及混合宽度访存（现有包没有）。

### 1.8 VLEN 参数化
- Coq 模型与 VLEN 无关（所有 `N` 是函数参数）。
- 合同头由模板实例化：`N(sew, lmul, vlen)`。生成器输出确定，库文件的 sha256 记入 ledger（三个 VLEN 各一个头 + 模板）。
- 差分测试在 VLEN 128/256/512 各跑一遍；Coq 数据文件由 check.py 现场生成。

## 2. HVX 表示

### 2.1 寄存器
- `HVX_Vector` = `struct { unsigned char s[128]; }`，`HVX_VectorPair` = `struct { unsigned char s[256]; }`（低半在前，沿用 W06）。lane = 字节（`UCharArray`）。
- 现状冲突：W06 用 128 个字节 lane，W15 用 32 个 `unsigned int` lane，**同名** `qcp_p_copy_HVX_Vector` 的合同类型不同。HVX 的置换/查表类指令（`vror`、`vshuff`、`vlut32`）都是字节粒度，字节 lane 是自然选择；32 位 lane 的操作（`vsplat_R`、`vand`、`vor`、浮点 load/store）写成"字节列表函数"：`hvx_u32_bytes (x) = [x&255; …]`，并提供 `hvx_words (V) : list Z`（小端 4 字节组合）视图和互逆引理。W15 的 `hvx_and_list/hvx_or_list/hvx_splat_list/...`（`list Z` 为 32 个 u32）在第二阶段通过 `hvx_words` 对应（交叉核对写成：`hvx_words (hvx_vand V W) = hvx_and_list (hvx_words V) (hvx_words W)`）。

### 2.2 访存
- 无对齐 load/store（`HVX_UVector` 解引用、`vstu_variable`）：load `Require 128 <= n && UCharArray::full(p, n, L)`（读 128 字节是 XNNPACK 的 `XNN_OOB_READS` 约定，也是指令的实际行为）；store `Require 128 <= m && undef_full(p, m)`，`Ensure full(p, 128, V) * undef_full(p+128, m−128)`。
- **对齐 store（`HVX_Vector` 解引用）：增加 `Require (size_t)p % 128 == 0`。** 真实指令是 `vmem`，地址低 7 位被忽略（`logs/probe-hvx-align-vlut32.txt`：写 `buf+129` 实际写到 `buf+128`）；W06 的 `qcp_p_store_HVX_Vector_uint8_t` 没有这个前提（REPORT 1.A2）。
- 元素类型不同的 load/store（`uint8_t*`、`float*`、`int*`）按指针元素类型分名（`qcp_p_load_HVX_UVector_uint8_t` / `…_float`），Coq 侧共用 `hvx_loadu_bytes` + 元素编码函数（`bytes_of_f32 : fp32 -> list Z` 等）。
- 尾部 store（`vstu_variable(p, n_bytes, v)`）：写恰好 `n_bytes` 字节，其余不写（W15 的差分已验证，`guard` 单元保持 `SENT`）。

### 2.3 指令语义
全部是确定的字节函数（`vror`: `Vd[k] = Vu[(k+Rt) & 127]`；`vshuff`: 按 `Rt` 的 7 个 bit 逐级交换；`vlut32`: `Rt&7` 选组、`(Rt>>1)&1` 选字节、否则 0；`vlut32or` 或进 `Vx`）。W06 的模型在 `Rt ∈ {0..10,15,16,31,63,64,255,256,−1,−2,0x12345678,0x7fffffff,0x80000000}` 上与 qemu-hexagon v67 无差异（`logs/probe-hvx-align-vlut32.txt`，4992 个 lane，0 不一致）；第二阶段会做完整差分。
- qemu-hexagon 7.2 仅支持到 v67；整数/字节 HVX 指令另在 11.1.3 的 v68–v73 上交叉。浮点 qf32/IEEE sf 指令 QEMU 都没有实现，库不包含（W08 的 HVX 尝试因此放弃）。
- 环境前提：`__HVX_ARCH__ >= 66`，128 字节向量模式，little-endian；`size_t` 在 Hexagon 上是 32 位（W15 已记录：证明按 64 位建模，kernel 只用到 `batch/4` 与 128 的比较）。

## 3. 关系式 vs 函数式（硬件非确定的处理）
| 来源 | 处理 | 依据 |
|---|---|---|
| RVV 尾部 | `exists T` + 活跃 lane 具名函数 | RVV 1.0 §3.4.3 |
| `vsetvl` | `vsetvl_rel` 关系 | RVV 1.0 §6.3：`VLMAX < avl < 2·VLMAX` 时 vl 由实现选 |
| RVV 浮点运算 | 确定函数，NaN 为规范 NaN | RISC-V F，§NaN generation |
| RVV `vfredusum` | 不在范围；加入时写成关系 | 归约顺序未规定 |
| HVX | 全部确定函数 | 现有指令都是整数/字节 |
没有其他"实现相关"行为被现有包使用。

## 4. 具名 Coq 函数的统一规则
- 每个 lane 运算**一个**规范函数；`_list` 函数由 `vgen` 机械生成；全库不出现同名不同义的函数。
- 每个规范函数在库里有三样东西：定义、长度引理（`Zlength (…_list vl …) = vl`）、对真实指令的差分测试记录。
- 第二阶段交叉核对：对每个包的每个具名函数 `f_pkg`，写 `Lemma f_pkg_eq : forall …, f_pkg … = rv_… …`（或蕴含）并编译，否则给出反例输入并在真实指令上执行。接口形状不同时写函数级等价引理，并在 REPORT 里用文字说明形状对应（第 1.7 节的 (A)(B)(C) 关系）。

## 5. 与规则工具、QCP 的接口约束
- 库的合同头不含函数体（用户 11-07）；W04 的 shim 函数体（已证明）可保留在各包，不进库。
- 合同中每个 `With` 变量、`@pre` 的用法沿用现有风格（它们已被 QCP 接受）。
- 不使用按值结构体实参（缺陷 B1）：寄存器全部指针形式。
- 不引入公理；`Print Assumptions` 只允许 STANDARD 白名单；不使用 `addr_of_arrow_field_inv`。
- QCP 的 `UIntArray::full` 要求列表长度恰好等于 `n`（`store_array_rec_Zlength`）：因此每个 list 级函数的**长度引理是合同可满足性的一部分**，必须证明；W09 的 `vfslide1up_vf` 在 `vl = 0` 时长度为 1，使 Ensure 不可满足（REPORT 1.A3）。

## 6. 差分测试方案（第二阶段）
- RVV：每个 (op, SEW, LMUL) 一个 C 测试函数 + Coq 数据文件（由 check.py 现场生成，不比对旧输出）。输入池 = 各包用例的并集 + 专门构造：
  - 浮点：40 个特殊模式两两组合（±0、±1、±Inf、qNaN/sNaN 带各种 payload 和符号、最小/最大非规格数、最大/最小规格数、舍入平局点 `2^-24`、`0x4b000000±1`……）+ 随机 + "指数在 1.0 附近"等偏置随机；
  - 整数：边界 `{MIN, MIN+1, −1, 0, 1, MAX−1, MAX}` + 随机；移位量扫 `0..2·SEW`；
  - `vl` 扫 `0..N`；`avl` 扫 `0..3N+8`、随机、`2^31..2^64−1` 的边界；
  - VLEN 128/256/512 × QEMU 7.2 与 11.1.3；另用 `rvv_ta_all_1s=true,rvv_ma_all_1s=true` 取尾部的两个极端，验证"活跃 lane 与尾部取值无关"。
- HVX：qemu-hexagon v67（7.2），整数/字节指令再在 11.1.3 的 v68–v73 上交叉；`Rt` 取全部 8 个组值 + 随机 32 位；load/store 取 0..127 的全部对齐偏移。
- 比较：算术类**逐位**比较（包括 NaN 位模式；不再用"模型为 NaN 则硬件任意 NaN"）。

## 7. 规模估计（第二阶段）
- RVV：89 个现用合同按 (op × LMUL) 归并后约 60 个 op 族；HVX 17 个。具名 lane 函数约 70 个。
- 交叉核对引理：104 个 (包, 具名函数) 对（见 inventory.json）。
- 用生成器产出合同头和差分 harness，避免逐条手写。

## 8. 需要监督者裁定的设计问题（先给推荐）
- **D1 store 形式。** 推荐 undef 形式（第 1.7 节）。代价：W07/W08 的 `full → full`（保留尾部旧值）合同不能直接对应；它们在每个输出字节最终都被写的前提下可导出。若监督者要求保留"只写部分、其余保持"的语义，则需要工具给出两个不同的合同名，库无法单独解决。
- **D2 浮点 lane 的 Coq 表示。** 推荐 `Z` 位模式（W10/W22/W14/W08 已用），取消 `FVec::full(list fp32)`（W09）。
- **D3 掩码 lane 类型。** 推荐 `unsigned char` 0/1。W09 用 `IntArray`，W10 用 `UIntArray`，W07 用 `CharArray`；各包若要切换需要改自己的 frontend 头，这不属于本 worker 的范围，仅在 REPORT 里列出。
- **D4 类型定义的所有权。** 推荐由库统一提供 `rvv_types.h` / `hvx_types.h`，包只 include。现状每个包在自己的 frontend/decls 里手写 `typedef struct v…_t`，字段类型彼此不同（1.2）。
- **D5 vl=1 / 特化合同。** W04/W14/W17 的 `vle8_i8m1`、`vle32_f32m1` 要求 `vl == 1` 且按单元素 `store(p, char, x)`。库给通用合同（`vl ≤ n`，数组形式），vl=1 的单元素形式靠调用点把 `store` 看成长度 1 的数组；两种形状之间的转换引理在第二阶段写。推荐：库只留通用合同。
- **D6 `_tu` 合同的别名限制。** W04/W14/W17 的 `vmax_tu`/`vfmax_tu` 要求 `qcp_a0 == qcp_a1`（`x = f_tu(x, x, y)`）。一般情形 `a0 ≠ a1` 在同一个合同名下无法同时表达（分离合取里同一个地址出现两次）。推荐保留别名限制，并在库里写明它是"原地累加"模式。
- **D7 `vsetvl` 确定性。** W14 把 `vsetvl` 写成"某个满足 `vsetvl_rel` 的函数 `vf`，同一 AVL 总得到同一 vl"（确定性）。这与关系式合同不能共用一个名字；W14 的确定性对硬件是真的（RVV 规定 vl 只依赖 AVL 与 vtype），关系式合同是它的超集，所以任何用关系式合同证明的结论对 W14 也成立，但 W14 当前的证明用到了确定性（`vsl_app`）。推荐库采用关系式；W14 若要保留确定性，需要由监督者决定是否接受"该包保留一份确定性合同"作为库外例外。
- **D8 掩码寄存器按"每元素一个 lane"建模**（而不是硬件的每元素一个比特紧凑排列）：所有 10 个包都如此，推荐保留；`vmerge` 之类只读 lane 值是否为 0。如果以后有 kernel 把掩码当整数寄存器处理（`vmv`、`vmand`、`vcpop`），需要新的合同与 lane↔位的映射。

---
## 第二阶段补记：裁定的落实与实现中发现的事实（2026-11-10）

监督者裁定 10–15 已按下列方式落实（实现在 `lib/rvv/`，合同头由 `gen_rvv.py` 生成，3 个 VLEN 各一个）：
- **cell（裁定 1、11）**：全部寄存器结构体字段是同宽无符号（`unsigned char/short/int`），浮点为比特模式，掩码为 `unsigned char` 0/1；有符号解释只在具名函数里（`s8/s16/s32`、`rv_max_s8`、`rv_slt32`…）。`vint8m8_t` 因此是 `UCharArray`，不再是 W04 的 `CharArray`。
- **load（裁定 2）**：一般形式 base+偏移：`b <= (size_t)p`、`((size_t)p - b) % sz == 0`、`((size_t)p - b)/sz + vl <= n`，结果取 `sublist(((size_t)p - b)/sz, n, L)` 的前 vl 个（W08 的形式，去掉 `InFloatArray`）。
- **store（裁定 10）**：`undef_full(p, vl)` → `full(p, vl, …)`。引理 `full |-- undef_full` 在 `RvvArray.v`（QCP 自带 `full_to_undef_full`，逐个数组模块重述）。**实测（`qcp_smoke/`，固化为 `lib/rvv/qcp_parse_check.py` 门禁）：** 调用者持有 `undef_full(out, n)`（n 大于 vl）时，QCP 报 `Cannot derive the precondition of function qcp_p_vse32_v_f32m2`——需要包自己的"数组按 m 切分"策略（W09 的 `float_array.strategies` 里有）。`m ≥ vl` 的前缀形式（W06/W10/W22）把切分放进合同，不需要策略；裁定选了精确形式，请知悉这个代价。
- **vsetvl（裁定 14）**：W14 的确定性形式（`With (vf : Z -> Z)`，`Require vsl_ok(N, vf)`，`__return == vsl_app(vf, avl)`）。关系式推论 `vsetvl_rel_of_vsl`、`vsl_ok_bounds` 在 `RvvModel.v`。**后果：** 调用 `__riscv_vsetvl_*` 的 kernel 必须在自己的规格里提供 `vf` 与 `vsl_ok(N, vf)`，并在每次调用处写 `/*@ where vf = vf */`（QCP 实测报错：`With variable vf not instantiated … Bind this variable in the call's where(...)`）。W04/W06/W07/W08/W09/W10/W17/W22 目前的规格里没有 `vf`，若改用库合同，它们的规格与不变式要相应修改（本任务不改包）。
- **vl 参数是 AVL（新发现）：** W14 kernel 的 `__riscv_vfredmax_vs_f32m8_f32m1(t0, fmax, N)` 把总元素数 `N` 当 `vl` 传入，编译器把它作为 `vsetvli` 的 AVL，硬件使用 `vl = vf(N)`。因此库对 `vfredmax` 采用 W14 的形式（`vsl_app(vf, qcp_a2)`，`0 < qcp_a2`，不要求 `≤ N`）；其余合同保留 `0 <= vl <= N`（收窄，可靠）。差分测试对 `vfredmax` 取 AVL ∈ [1, 4N)，并用同一次运行的 `vsetvl_e32m8` 表还原 `vf`。
- **裁定 3（可交换二元浮点运算写成"两值关系"）对 RVV 不需要：** RISC-V 的 NaN 结果恒为规范 NaN `0x7fc00000`，与操作数顺序无关（实测：`Inf·0`、`qNaN·1`、交换操作数，各 lane 均为 `0x7fc00000`，`logs/probe-nan-rvv.txt`），所以 RVV 一侧是确定性合同。若监督者仍要求统一写成两值关系，请说明（那会引入不属于 RVV 手册的非确定性）。
- **`vfcvt.f.x.v`**：规范函数用 `binary_normalize … (s32 a) 0 false`（可计算），而不是 QCP 的 `fp32_of_Z`（经实数舍入，`vm_compute` 无法求值：第一次运行时对应的数据文件 30 分钟不收敛，已终止并换定义）。二者的等价性由 W07 交叉核对处理。
- **掩码 lane（裁定 15）**：`vbool16_t`、`vbool8_t` 为 `unsigned char` 数组，长度 = 对应 e32 寄存器的元素数；差分测试里掩码输入由 `vmsne.vx` 构造、输出由 `vmerge.vxm` 读出。
- 未覆盖：不带 `_tu` 的一般别名形式（裁定 13）、`vl == 1` 的单元素形式（裁定 12，靠通用合同导出）、带掩码的 `_m` 变体（无包使用）。
