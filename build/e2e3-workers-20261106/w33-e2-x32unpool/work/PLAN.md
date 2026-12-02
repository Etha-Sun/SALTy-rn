# W33 / E2-22：x32-unpool（x86 SSE2 → RVV + HVX）第一阶段 PLAN

日期：2026-11-13。本轮只做规划与可行性探针，**没有**生成目标代码、没有改 `impl/`、没有开始证明。XNNPACK 固定在 `867d5a34`，只读。工具：`tools/rvv_ptr_lower` 仓库当前版本 `rvv_ptr_lower 1.21.0`（`rvv_ptr_lower.py` sha256 `431eba80b86ab16821d5ba05bcbd7babbae20226ba84a02fbeccb8677292c37c`）；统一库 `intrinsics-v1.6.6`（只读）。

## 0. 结论（一句话）
可以做；RVV 一侧现有统一库和规则工具已经够用，HVX 一侧在**执行层**已可行（20000 例与参考逐字相同），但**证明层**卡在两处共享缺口（规则工具 R37 不接受 `uint32_t*` 指针做 HVX 向量存取；统一库没有 32 位字内存视角的 HVX 存储合同），x86 一侧还缺 1 个 intrinsic 和 2 处字内存变体、1 条规则。这些缺口要在第二阶段开头由维护者补齐，否则 HVX 包无法进入证明；RVV 包不依赖它们（x86 源侧的缺口两个包都依赖）。

## 1. 源 kernel 与注册位置
| 项 | 内容 |
|---|---|
| 源（x86） | `src/x32-unpool/x32-unpool-sse2.c`，函数 `xnn_x32_unpool_ukernel__sse2`，sha256 `1a2146f26dd9a9fd89f9b6a6c1a3b5cb57e06aee5d60fbc34f3510759fb80b9e` |
| 注册 | `src/configs/unpool-config.c`：`XNN_ARCH_X86 \|\| XNN_ARCH_X86_64` 分支，**第 43 行** `if (hardware_config->arch_flags & xnn_arch_x86_sse2)` → **第 44 行** `x32_unpool_config.unpool = XNN_INIT_UNPOOL_UKERNEL(xnn_x32_unpool_ukernel__sse2);`（受第 42 行 `#if XNN_ENABLE_SSE2` 保护）；无 SSE2 时第 48 行回退 scalar。x86 没有 AVX/AVX2 版本，也没有 consistent-arithmetic 分叉（整数搬运）。以上行号以 config 文件为准，实施时再逐行核对一次并记入 ledger |
| RVV / HVX 回退 | 两者都落入第 52–53 行的 `#else` 分支：`xnn_x32_unpool_ukernel__scalar`（`XNN_ARCH_RISCV` 和 `XNN_ARCH_HEXAGON` 在 `common.h:61/67` 定义，但 config 里没有对应分支）。**性能基线 = `src/x32-unpool/x32-unpool-scalar.c`**（sha256 `471f75cc179a5eab8ca16fb271bccd2ec6099504deb4b6354b4cb118842eb0fa`），本轮不测 |
| 同族其他变体 | `x32-unpool-neon.c`、`x32-unpool-wasmsimd.c` 不在 E2 范围（E2 的源只取 x86）；neon 的算法与 sse2 逐行同构，可作目标写法的参考 |
| 签名 | `void f(size_t kernel_elements, size_t channels, uint32_t fill, const uint32_t* input, const uint32_t* index, uint32_t** output)`（`unpool.h` 宏 `DECLARE_X32_UNPOOL_UKERNEL_FUNCTION`） |

**算法**（sse2 与 scalar 与 neon 同构）：
1. 填充阶段：对 `output[0..kernel_elements-1]` 的每个窗口（`channels` 个 u32），全部写成 `fill`。sse2：4 字一组 `_mm_storeu_si128`，尾部 `c & 2` 用 `_mm_storel_epi64`（2 字），`c & 1` 用标量 `*((int*) o) = _mm_cvtsi128_si32(vfill)`。
2. 散射阶段（标量，三个 ISA 完全相同）：`for t in 0..channels-1: *(uint32_t*)((uintptr_t) output[index[t]] + 4*t) = input[t]`。
3. 两个阶段都是 `do { … } while (--n != 0)`，所以 `kernel_elements ≥ 1` 且 `channels ≥ 1` 是进入的前提（否则 size_t 回绕）。

**等价性的关键事实**（已在本机验证，见第 9 节）：填充写的值全是同一个 `fill`，所以窗口之间的写入顺序无关；散射阶段两侧代码相同、顺序相同。因此即便 `output[]` 里的窗口互相**相等或部分重叠**，sse2 与 scalar 结果也逐字节相同（本机 200000 例，其中 241547 对窗口完全相同、1774271 对部分重叠，0 个不一致）。这决定了 spec 可以用"单一后备缓冲区 + 任意偏移"的模型（见第 6 节），比"窗口两两不相交"强。

**XNNPACK 实际调用方的约束**（用于第 7 节的条件依据）：
- `src/operators/unpooling-nhwc.c:50`：`pooling_size == 0` 被拒绝（`kernel_elements ≥ 1`）；`:154` `channels == 0` 被拒绝（`channels ≥ 1`）；`:161/170` `input_pixel_stride ≥ channels`、`output_pixel_stride ≥ channels`。
- `src/indirection.c:934–964` `xnn_indirection_init_unpool2d`：窗口指针 = `output + (…)*output_pixel_stride`，下标用 `min(doz(…), output_height-1)` 夹紧，**同一输出像素可以在一个池化窗口里重复出现**（边缘和 padding），所以窗口指针可以相等；因为 `output_pixel_stride ≥ channels`，实际调用不会出现部分重叠，但都落在**同一个输出张量**里。
- `src/operator-run.c:1025–1041` `xnn_compute_unpooling`：`ukernel(pooling_size, channels, fill_value, input, index, indirect_output)`。
- 测试：`test/unpool-microkernel-tester.h`：`p ≥ 1`、`c ≥ 1`，`index` 取自 `[0, p-1]`，窗口取自同一个 `y` 缓冲区并打乱顺序；`test/x32-unpool.cc` 第 70–115 行有 sse2 的测试。
- kernel 内部没有 assert 保证 `index[t] < kernel_elements`；越界会读 `output[]` 之外的内存（C 未定义行为）。调用方 index 来自 maxpool 的 argmax，范围在 `[0, pooling_size-1]`。

## 2. 目标思路（算法逐段沿用源）
目标是新写的 C 文件，风格像 `gen/`：`src/x32-unpool/x32-unpool-rvv.c`（函数 `xnn_x32_unpool_ukernel__rvv`）和 `src/x32-unpool/x32-unpool-hvx.c`（`xnn_x32_unpool_ukernel__hvx`）。签名、`unpool.h` 的宏声明沿用；两个目标都**保留源的两阶段结构**：向量填充 + 标量散射。**不换成 `vsuxei32`/`vscatter` 之类的新算法**，散射阶段的 C 代码与源逐字相同（含 `uintptr_t` 偏移写法）。

**RVV**（向量长度无关；不用任何浮点，`frm` 与结果无关，ledger 仍记 `frm = RNE` 以符合共同规则 7）：
```c
const size_t vlmax = __riscv_vsetvlmax_e32m8();
const vuint32m8_t vfill = __riscv_vmv_v_x_u32m8(fill, vlmax);   // splat once, all lanes defined (vl = vlmax)
do {                                       // per window
  uint32_t* o = *os++;  size_t c = channels;
  do { size_t n = __riscv_vsetvl_e32m8(c);  __riscv_vse32_v_u32m8(o, vfill, n);  o += n;  c -= n; } while (c != 0);
} while (--kernel_elements != 0);
/* scatter loop: identical to the source */
```
- **LMUL = 8**：库里只有 `vmv_v_x_u32` 和 `vse32_v_u32` 的 m1/m2/m8 三个合同（没有 m4），m8 对一个只是 splat + 存储的循环最合适（寄存器压力为零）。m8 的 `VLMAX = 8·VLEN/32`：VLEN 128/256/512 下分别是 32/64/128，库合同 `__riscv_vsetvlmax_e32m8`（各 `rvv_contracts_vlen{128,256,512}.h:256`）逐一核对为 `32/64/128`，`vsetvl_e32m8` 的上界同理（本轮读过 vlen256 的 64 和 vlen128/512 的 `vsetvlmax`）。三个 VLEN 各一份头文件。
- 尾部由 `vsetvl` 处理（非确定的三段模型下 `1 ≤ n ≤ min(c, VLMAX)`，循环因 `n ≥ 1` 终止）；`vse32` 只写前 `n` 个 lane，这些 lane 来自 `vmv` 的 vl=vlmax，全部已定义。无尾部无关（tail-agnostic）问题。
- x86 的"4 字块 + 2 字 + 1 字尾部"在 RVV 中是 `vsetvl` 的循环形式（RVV 的惯用写法），属于"目标 ISA 没有对应指令时用等价指令序列"，写进报告。

**HVX**（整数/搬运，允许做；`__HVX_ARCH__ = 68`、`__HVX_LENGTH__ = 128`，与库一致）：
```c
const HVX_Vector vfill = Q6_V_vsplat_R((int) fill);
do {
  uint32_t* o = *os++;  size_t c = channels;
  for (; c >= 32; c -= 32) { *((HVX_UVector*) o) = vfill; o += 32; }   // unaligned full-vector store
  if (c != 0) { Q6_V_vstu_variable(o, c * sizeof(uint32_t), vfill); }  // masked tail, 4..124 bytes
} while (--kernel_elements != 0);
/* scatter loop: identical to the source */
```
- 与源同构：整向量循环 + `if (c != 0)` 尾部。尾部用 `Q6_V_vstu_variable`（XNNPACK 自己的 polyfill，W15 同样用它做 float 尾部），**不**改成标量尾部（ADDENDUM 第 1 条禁止去向量化）。`if (c != 0)` 必须保留：库的发现 #1——`vstu_variable(addr, 0, v)` 在 128 字节对齐地址会写满整个向量；我们的调用 `n = 4c ∈ [4,124]`，不可达。
- 目标文件头照 `x8-lut-hvx-vlut32-u128.c` 的写法（包含 `hexagon_protos.h`、`hvx_hexagon_protos.h`、`src/xnnpack/intrinsics-polyfill.h`）。

## 3. HVX 是否可行及依据
**执行层：可行（已探针）。** 一次性探针 `probe/hvx/probe_hvx_unpool.c`（**不是**目标，只验证工具链）：`Q6_V_vsplat_R` + `HVX_UVector` 存储 + `Q6_V_vstu_variable` 尾部 + 标量散射，与同一二进制里的标量参考逐字比较，随机 k=1..6、c=1..150、窗口偏移随机（会产生相等和部分重叠窗口），20000 例。
- 编译：`zig cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv68+hvx_length128b -O1 -static`（`__HVX_ARCH__=68`，`__HVX_LENGTH__=128`）；
- `qemu-hexagon-static -cpu v67`（7.2）：`mismatches=0`，rc=0；
- QEMU 11.1.3 `-cpu v73`：`mismatches=0`，rc=0。
- 日志 `logs/hvx-probe.log`（本轮重跑）；脚本 `probe/hvx/run_probe.sh`。
- 用到的指令全是整数/搬运（`vsplat`、非对齐向量存取、`vstu`），不涉及 qf32/IEEE，QEMU 能执行。
- 参考侧在探针里是内联的标量副本，不是 XNNPACK 的 `x32-unpool-scalar.c` 编译产物；第二阶段的差分测试要改成链接真正的 scalar `.c`。

**证明层：卡在共享缺口**（第 4 节）。工具链（规则工具）对 HVX 草稿的结果：`probe/tt/hvx/k.c` → `REJECTED`，规则 `VECEXPR`："assignment to a vector lvalue that is not a local variable or a `*(VT *)p` store"（`logs/tool-hvx.log`）。原因（读 `rvv_ptr_lower.py:742–771`）：R37 的 `load_info` 只接受指针指向 `char/signed char/unsigned char/void` 的 `*((HVX_UVector*) p)`，而我们的 `o` 是 `uint32_t*`。W06 的 x8lut 用 `uint8_t*` 所以能过。

## 4. 需要的 intrinsic 与规则（缺口一次列全）
### 4.1 已有，可直接用（统一库 v1.6.6）
- RVV（三个 VLEN 的头文件都有）：`__riscv_vsetvlmax_e32m8`、`__riscv_vsetvl_e32m8`（非确定三段模型，`vsl_app`）、`qcp_p_vmv_v_x_u32m8`、`qcp_p_vse32_v_u32m8`（`UIntArray`，`uint32_t*`）。**RVV 不缺任何东西。**
- HVX：`qcp_p_Q6_V_vsplat_R`、`qcp_p_Q6_V_vstu_variable`（`void*`，字节视角，`1 ≤ n ≤ 128`）。
- x86：`qcp_copy___m128i`、`qcpo__mm_cvtsi128_si32`（有）。

### 4.2 缺口（将写成 `REQUEST-INTRINSIC.md` / `REQUEST-TOOL.md`，内容与本节一致）
| # | 类型 | 内容 | 用在 | 依据 / 建议语义 |
|---|---|---|---|---|
| X1 | x86 库 | `_mm_storeu_si128` 的 **32 位字内存**变体（宏旗标，类比库里已有的 `VEKTO_X86_LOADU_SI256_I32`）：`Require 4 <= m && UIntArray::undef_full(a0, m) * UIntArray::full(a1->s, 4, V)`，`Ensure UIntArray::full(a0@pre, 4, V) * UIntArray::undef_full(a0@pre + 4*sizeof(unsigned int), m - 4) * …` | 源侧填充循环 | 现有只有 `VEKTO_X86_BYTES_CHAR/UCHAR` 字节视角（`x86_contracts.h:610–619`），而本 kernel 的输出缓冲区是 `uint32_t` 数组，散射阶段也按 `uint32_t` 写同一块内存，字节视角和字视角在同一个函数里混用，QCP 的数组资源没法自动换视角 |
| X2 | x86 库 | `_mm_storel_epi64` 同样的字内存变体：写 `V[0..1]` 两个字，`Require 2 <= m && UIntArray::undef_full(a0, m)` | 尾部 `c & 2` | 同上 |
| X3 | x86 库 | 128 位 `_mm_set1_epi32(int)`：结果 4 个 lane 都是 `a0 mod 2^32`（`x86_mm_set1_epi32 := repeat (a mod 2^32) 4`），出参形式 `qcpo__mm_set1_epi32(__m128i*, int)` | `vfill` | 库里只有 `_mm256_set1_epi32`（8 lane）、`_mm_set1_epi8`、`_mm_set1_epi64x`（`x86_contracts.h:450–462`），没有 128 位 epi32 |
| T1 | 规则工具 | 新规则（草案）**SGNCAST**：标量存储 `*((int*) p) = e;`，其中 `p` 的静态类型是 `uint32_t*`（`unsigned int*`），改写为 `*p = (uint32_t)(e);`（反向 `uint32_t*`→`int*` 同理，且 `int`/`unsigned` 以外同宽整数同理）。依据：C11 6.5p7 允许经有符号/无符号对应类型访问同一对象；6.3.1.3p2 int→unsigned 为模 2^32，二者对象表示相同，值的位型不变；源码里是 `sse2.c` 第 37 行 `*((int*) o) = _mm_cvtsi128_si32(vfill);` | 源侧尾部 `c & 1` | 我**预期** QCP 对"通过 `int*` 写入 `UIntArray` 资源"会报 "cannot derive writable memory permission"（`undef_data_at int` 与 `uint` 是不同的资源），但这一点**我没有证实**：本轮的 QCP 微探针（`probe/qt1/t1.c`、`t3.c`，`logs/qcp-micro*.log`）连最普通的 `*o = (uint32_t) v` 都报同一个错误，说明我的最小单元缺少项目里 `ptr_array/uint_array` 那套 strategies 的上下文，结果无效，**不能作为证据**。第二阶段第一步用 w08/w26 的 strategies 目录重做这个最小复现，再决定是否真的需要 T1 |
| T2 | 规则工具 | R37 的指针指向类型放宽：HVX `*((HVX_UVector*) p) = v` / 读取，`p` 为 `uint32_t*`（`int*`、`float*`）时生成 `qcp_p_store_HVX_UVector_uint32_t(p, &v)`，元素类型取 `UIntArray`（当前 `LOAD_POINTEES = CHAR_CLASS ∪ {void}`，`rvv_ptr_lower.py:357–358`） | HVX 填充整向量 | 见第 3 节：`VECEXPR` 拒绝 |
| H1 | HVX 库 | `qcp_p_store_HVX_UVector_uint32_t(uint32_t *a0, const HVX_Vector *a1)`：`Require 32 <= m && UIntArray::undef_full(a0, m) * UCharArray::full(a1->s, 128, V)`；`Ensure UIntArray::full(a0@pre, 32, hvx_words(V)) * UIntArray::undef_full(a0@pre + 32*sizeof(unsigned int), m - 32) * …`（`hvx_words` 已在 `HvxModel.v`；库里的 `_int` 版用的是 `hvx_store_i32`，`_uint32_t` 版语义相同只是 lane 取无符号） | HVX 填充 | 库现有 `_uint8_t/_float/_int` 三个元素类型（`hvx_contracts.h:84–120`），没有 `uint32_t` |
| H2 | HVX 库 | `Q6_V_vstu_variable` 的**字内存**变体（宏旗标，同 X1 思路）：调用点 `qcp_a0` 指向 `UIntArray`，`n = 4c`，`Require 4 <= qcp_a1 && qcp_a1 <= 124 && qcp_a1 % 4 == 0 && qcp_a1/4 <= m && UIntArray::undef_full(qcp_a0, m)`；`Ensure UIntArray::full(qcp_a0@pre, qcp_a1/4, hvx_words_prefix(…)) * UIntArray::undef_full(…, m - qcp_a1/4)` | HVX 尾部 | 现有合同是 `void*` + `UCharArray`（`hvx_contracts.h:176–181`）。**不能**在 kernel 里写一个小 wrapper 来换视角：`c * sizeof(uint32_t)` 含常量实参，不满足平凡转发条件（COMMON-RULES 第 4 条方案 b），必须证函数体，而函数体里调用的仍是字节合同，视角问题原样出现。差分测试要点：同一指令的字节输出与现有 `hvx_vstu_bytes` 一致（只是视角不同）；n = 4..124 步长 4 全覆盖 |
| H3（备选，非首选） | 库 | 若维护者不想加变体：改提供**视角转换引理**（Coq 里已证的 `UIntArray::undef_full(p,n) ⊢ UCharArray::undef_full(p,4n)` 与 `UCharArray::full(p,4n,bytes_of_words W) ⊢ UIntArray::full(p,n,W)`），在 kernel 里用 `Assert` 提示调用；这对 QCP 自动化较重，我**不推荐** | — | — |

**建议**：X1/X2/X3/H1/H2 都是"同一指令换一个内存视角"的小增量，沿用库里 `VEKTO_X86_LOADU_SI256_I32` 的旗标模式，差分测试在已有框架里加几个用例组即可；T1/T2 是两条局部规则，都保持语义。

## 5. 可复用的旧包（预计复用比例，按工作量粗估）
| 旧包 | 复用什么 | 预计 |
|---|---|---|
| `w26-e3-transposec`（x32-transposec） | x86 SSE X-C 单元的整条流程（`--isa x86 --preprocessed`、do-while + R15）、`manual-rewrites/` 目录结构与签字流程（`bh = bh;`）、`check.py` 里"工具输出 + 补丁重生成被证程序并校验补丁 sha256"的写法、x32 纯数据搬运的差分测试 harness | 流程与 harness 约 70% |
| `w06-e2-x8lut`（含 HVX） | HVX 目标文件的头与写法、zig/QEMU v67 差分脚本、`HVX_UVector` 存取的规则工具路径（`uint8_t*`）、HVX 包的 `check.py` 与 ledger 环境前提（`__HVX_ARCH__`、向量长度） | HVX 包骨架约 60% |
| `w08-e2-f32ibilinear`（`pkg-v3`） | **指针表 + `uintptr_t` 偏移**：`PtrArray`、`ptr_array.strategies`、`ib_addr`/`ib_rows_ok` 这类"窗口都落在同一后备数组"的 Coq 谓词写法、两份输出数组共同初始内容（C-013）、桥接合同的结构；已经证明过 `(uintptr_t) input[i] + input_offset` 这一类表达式 QCP 可处理 | 指针表建模约 60% |
| `w01-v2-template`（`f32-vadd-v2`） | v2 包布局、`check.py` 门禁框架（调用闭包、Print Assumptions、非空性见证）、RVV 三个 VLEN 的 loop 写法与 `vsetvl` 非确定模型下的归纳法 | 框架约 80% |
| `w03-hvx-probe/work/notes/part2-research.md`、统一库 `hvx/coq/HvxModel.v`、`HvxMem.v` | HVX 指令语义、`hvx_words`/`bytes_of_words` | 引用 |
| `intrinsics-v1.6.6/rvv/RvvModel.v`（`vmv_v_x`、`vse32`、`vsl_app`） | RVV 合同的 Coq 模型 | 直接用 |

## 6. spec 草案（需监督者确认建模选择 M-U1/M-U2）
`spec.c` 只含 `equivalent`。设两个输出后备缓冲区 `ya`、`yb`（各 `N` 个 u32，初始内容 `Out` 相同，类比 w08 的 C-013），两张指针表 `Ta`、`Tb`（各 `k = kernel_elements` 项），第 `j` 项分别等于 `ya + 4*off_j` 和 `yb + 4*off_j`（两侧同一偏移序列 `off`），`input` `X`（`channels` 项）、`index` `I`（`channels` 项）、四者之间两两不相交：
```
equivalent(k, c, fill, input, index, tab_a, tab_b, ya, yb)   // 具体形参在第二阶段定；A = sse2，B = rvv 或 hvx
Require 0 < k && 0 < c && Zlength(Off) == k && Zlength(Out) == N &&
        (forall j, 0 <= Off[j] && Off[j] + c <= N)      // C-U3：每个窗口完整落在缓冲区里
        (forall t, 0 <= I[t] && I[t] < k)               // C-U4
        tables/arrays pairwise separate                  // C-018 的扩展
Ensure  outputs_related(Ya', Yb')   // = 逐元素相等（整数数据，不涉及 NaN）
```
- **M-U1（单一后备缓冲区）**：所有窗口落在同一数组 `Y` 内、偏移任意——相等、部分重叠都允许。这比"窗口两两不相交"强，且恰好覆盖 XNNPACK 实际的相等窗口（夹紧下标）。依据：第 1 节的差分结论（顺序无关性）和调用方都在同一个输出张量。不覆盖"窗口分属互不相邻的多个独立分配"（C 里跨分配的指针算术本来就没有定义，所以这不是实际缺口）。
- **观察关系**：整个 `Y` 数组（含未被窗口覆盖的单元）逐 u32 相等——比只比窗口强，且同时检查了"没有越界写"。默认逐位相等，不放宽。
- 填充阶段的函数式规格：`fill_win(Y, off, c, fill)` 把 `[off, off+c)` 置为 `fill`；`fill_all = fold` 于 `Off`；`scatter_all` 依次执行 `Y[Off[I[t]] + t] := X[t]`。A 和 B 两侧的 kernel 证明各自证到同一个具名 Coq 函数 `unpool_ref(...)`，比较器就是 `unpool_ref = unpool_ref`（所以比较器很薄，主要成本在两侧 kernel 证明）。
- 散射阶段两侧 C 代码相同，其循环不变量、辅助引理在 A/B 间共用；填充阶段则各不相同（x86 4-2-1，RVV `vsetvl` 循环，HVX 32 + `vstu`）。
- x86 / RVV / HVX 的包：按"一个算子迁移到 RVV 和 HVX 算两次迁移，分别证明、分别报告"（ADDENDUM 第 8 条）做成两个包 `x32-unpool-sse2-vs-rvv`、`x32-unpool-sse2-vs-hvx`；x86 一侧的 kernel 证明在两个包里是同一份拷贝，各自自包含、各自重跑。

## 7. 预计登记的条件
| 编号（沿用/新） | 内容 | 排除的反例 | 来源类别 |
|---|---|---|---|
| C-018（沿用） | `input`、`index`、指针表和输出缓冲区两两不相交，不证原地 | 输出与 `input`/`index`/`output[]` 表重叠的调用 | 我们自己的选择（同其他逐元素 kernel；这里 `input`/`output` 同为 u32，所以适用）。注意：窗口**之间**的相等/重叠**不**排除 |
| C-U1（新） | `kernel_elements ≥ 1` | `kernel_elements = 0`：`do-while` 先执行一次再 `--0` 回绕为 `SIZE_MAX`，窗口表越界读 | XNNPACK 运行时强制：`unpooling-nhwc.c:50`；tester `p != 0` |
| C-U2（新） | `channels ≥ 1` | 同上，`channels = 0` | XNNPACK 运行时强制：`unpooling-nhwc.c:154`；tester `c != 0` |
| C-U3（新） | 每个窗口 `[Off[j], Off[j]+channels)` 完整落在 `Y` 内 | 越界写（x86 向量存储在 `c≥4` 时本来就不会越过窗口，但窗口本身越界就是 C 未定义） | C 未定义行为（对象边界）；调用方保证见 `indirection.c:957` + `output_pixel_stride ≥ channels` |
| C-U4（新） | `index[t] < kernel_elements`，`t < channels` | `output[index[t]]` 读越界 | C 未定义行为（读 `output[]` 表之外）；kernel 里没有 assert；调用方 index 来自 maxpool argmax；tester `i_rng(0, p-1)` |
| M-U1（新，模型选择） | 单一后备缓冲区，窗口偏移任意（见第 6 节） | — | 我们自己的选择，比"窗口不相交"弱前提 |
| C-013（沿用 w08） | 两份输出缓冲区初始内容相同（观察整个缓冲区需要这个前提） | — | 我们自己的选择 |
| G | 环境前提：x86-64 小端、SSE2；RVV：`frm = RNE`（不使用浮点，无影响）、VLEN 128/256/512；HVX：`__HVX_ARCH__ = 68`、`__HVX_LENGTH__ = 128`、v67 QEMU 执行证据 | — | 共同规则 7 |
| NaN | **不涉及**（纯整数搬运），不需要 C-017 / C-017b | — | — |

## 8. 工作量估计（相对 w08/w26，不给小时数）
- **(a) 目标生成与差分测试**：小。两个目标各十几行；差分对象是 x86 sse2（本机）、scalar 参考、RVV（`qemu-riscv64-static`，三个 VLEN）和 HVX（v67 7.2 + v73 11.1.3）。用例：k=1..9、c=1..>3 个 `VLMAX`（RVV m8 在 VLEN=512 时 VLMAX=128）、窗口相等/部分重叠/随机、index 重复、`fill` 取特殊值、缓冲区两端放哨兵。
- **(b) 共享的 Coq 几何与规格库**（`fill_win`/`scatter_all`/`unpool_ref`、指针表谓词，参照 w08 `IbSpec`）：中等，是这个包最新的部分。
- **(c) x86 kernel 证明**：中等。三层循环（外层窗口 do-while、内层 `for c >= 4`、尾部 `c & 2/1`）加散射 do-while；`Z.land` 的小范围引理；重叠窗口导致每次存储要把整数组拆成"前缀/窗口/后缀"（`seg`/`missing_i` 一类，w08 有模板）。
- **(d) RVV kernel 证明 × 3 VLEN**：中等偏小：循环不变量里 `o`、`c` 与"已填充前缀"，`vsetvl` 非确定性下用 `1 ≤ n` 保证进展；三个 VLEN 只差库头文件，证明脚本参数化。
- **(e) HVX kernel 证明**：与 (c) 类似但更短，**但被 H1/H2/T2 阻塞**（见第 4 节）。
- **(f) 桥接合同、比较器、`check.py`、ledger、见证**：中等，主要是套用模板。
- 总体：比 w08 的数值部分轻很多（没有浮点），比 w26 的几何轻一些，核心难点是**指针表 + 重叠窗口 + 字/字节内存视角**。

## 9. 风险与需要监督者裁定的问题
1. **QCP do-while 崩溃（高概率）**：源和两个目标都是 `do { …; for(;c>=N;…){…} if (c != 0) {…} } while (--k)` 的形态——与 W08 `pK6.c` 和 W26 已签字的 `bh = bh;` 补丁（`manual-rewrites/02-sse-bh-selfassign.patch`，用户 11-09 20:40Z 签字，只覆盖该补丁当前内容）是同一形态。预期符号执行 rc=139。**推荐**：请用户批准"在内层 for 之后、`if (v != 0)` 之前插入 `v = v;`"作为一条**通用规则工具规则**（不是每个包一个手工补丁），否则第二阶段每个单元都要新补丁、新签字。RVV 目标的循环是 `do { vsetvl…} while (c != 0)` 嵌套，形态不同，是否崩溃要试了才知道。
2. **x86 `(int*)` 字写入（T1）**：是否真是阻塞尚未证实（见 T1 行的说明）；第二阶段第一件事是用项目 strategies 重做最小复现。
3. **HVX 证明层缺口（T2/H1/H2）**：RVV 包不依赖它们，建议两个包的节奏分开：先做 RVV 包，HVX 等库/工具补齐。若维护者暂时不补，HVX 包会停在"目标已冻结 + 差分通过"，不进入证明（这是 HVX 作为"统一库第一批 intrinsic 探路"的预期产出之一）。
4. **QEMU 稳定性**：RVV 在 `qemu-riscv64-static`（7.2）上的偶发段错误按 COMMON-RULES 用 11.1.3 交叉核对。
5. **HVX 的 `vstu` n=0 边界**：只在 `c = 0` 时可达，已被 `if (c != 0)` 排除；库合同 `1 ≤ n` 与之相容。
6. **不确定项**：我没有证实 (i) 工具对 `output[i]` 这类 `uint32_t** + uintptr_t` 算术的行为在本 kernel 上是否与 w08 一致（w08 里是 `const float**`，类型不同）——第二阶段先用规则工具处理 x86 单元并做最小 QCP 符号执行；(ii) 整核 QCP 规模；(iii) `native_dt` 的 x86 侧编译选项是否等价于 XNNPACK 实际构建（`native_dt` 是前一次运行留下的二进制，编译命令没有记录，本轮只重跑了它；第二阶段的差分要在冻结文件上重做并记录编译命令）。

## 10. 本轮探针记录（一次性，不进包）
| 探针 | 结论 | 位置 |
|---|---|---|
| x86 源与 scalar 的本机差分（gcc，原生）：200000 例，k=1..9，c=1..40，窗口随机偏移（含相等、部分重叠） | 0 不一致；`alias_pairs=241547`、`partial_overlap_pairs=1774271`（本轮重跑） | `probe/native_dt.c`；`logs/native_dt.log` |
| 规则工具 `--isa x86` 处理 sse2 源 | `OK … rewrites=17`；输出 X-C 形式（`qcpo__mm_set1_epi32(&vfill, …)`、`qcpo__mm_storeu_si128((__m128i*) o, &vfill)`、`qcpo__mm_storel_epi64`、`qcpo__mm_cvtsi128_si32`），do-while 条件被 R15 移到循环体末尾；`(int*)` 写和散射行保持原样 | `probe/x86/x32-unpool-sse2.normalized.c`、`logs/probe-x86.log` |
| 规则工具 `--isa rvv` 处理 RVV 草图 | `OK rewrites=12 rejections=0` | `probe/tt/rvv/`，`logs/tool-rvv.log` |
| 规则工具 `--isa hvx` 处理 HVX 草图 | `REJECTED`（`VECEXPR`，`uint32_t*`） | `probe/tt/hvx/`，`logs/tool-hvx.log` |
| HVX 执行探针（见第 3 节） | 20000 例 0 不一致，QEMU 7.2 v67 与 11.1.3 v73 | `probe/hvx/`，`logs/hvx-probe.log` |
| QCP 微探针（int* 写入 UIntArray；指针表散射） | **无效**：连普通 `*o = v` 也报 "cannot derive writable memory permission"，单元缺少项目 strategies | `probe/qt1/`，`logs/qcp-micro*.log` |

草图 `probe/tt/{hvx,rvv}/k.c` 与 `probe/hvx/probe_hvx_unpool.c` 是一次性可行性草稿，标注 "THROW-AWAY"，不是 E2 目标，冻结时会重新写。进程已清理（`pgrep` 确认无残留 qcp/coqc/qemu/zig）。

## 11. 第二阶段的第一批动作（待监督者批准后）
1. 重做 QCP 最小复现（带项目 strategies），确认 T1 是否必要；
2. 冻结 RVV 目标并完成三个 VLEN 的差分测试；
3. `impl/` 放源原版（sha256 如上）和冻结的 RVV 目标，规则工具处理两侧，建立 v2 包骨架（以 `w01-v2-template` 和 w08 `pkg-v3` 为底）；
4. 并行：提交 `REQUEST-INTRINSIC.md`（X1–X3、H1–H2）和 `REQUEST-TOOL.md`（T1–T2、do-while 自赋值规则的批准请求）；
5. 库补齐后做 HVX 目标冻结、差分和 HVX 包。
