# W34 E2-23 xx-pad（x86 SSE2 → RVV + HVX）第一阶段计划

2026-11-13。只做第一阶段：没有生成目标代码，没有写 spec，没有跑 QCP/Coq。做过的实际操作只有：读 XNNPACK 源码和测试、读统一库 v1.6.6 的合同文本、用仓库规则工具 v1.21.0 对 x86 源码做了一次 lowering 探路（`logs/lower-x86-probe2.log`，产物 `scratch/lower-x86b/`）。

**结论：计划完成，等监督者审。** 无阻塞。第 6 节有 1 条必须补的 intrinsic 请求（x86 `_mm_cvtsi32_si128`），第 9 节有 3 个需要监督者裁定的设计点（推荐方案都已给出）。

## 1. 源 kernel 与注册位置

- 源：`benchmark/XNNPACK/src/xx-pad/xx-pad-p16-sse2-u16.c`，`xnn_xx_pad_ukernel_p16__sse2_u16`，sha256 `fc0904fbb882a5f55617743f59757a4fb875a43ee2c85a2f7056b643bb04ee61`（XNNPACK `867d5a3447`；`scratch/impl/` 里的拷贝与它逐字节相同）。
- 注册：`src/configs/xx-pad-config.c:34-38`（`XNN_ARCH_X86 || XNN_ARCH_X86_64` 分支，`#if XNN_ENABLE_SSE2` 且 `arch_flags & xnn_arch_x86_sse2` 时赋值）。**与 brief 一致，没有偏离。** 注意：x86 分支里没有 scalar 回退——没有 SSE2 时 `ukernel` 保持 NULL（与本任务无关，只记一笔）。`src/xx-pad/xx-pad.inc:6-8` 同样登记 SSE2 版本。
- 这个 kernel 不属于 "consistent-arithmetic" 路径问题：整数/字节搬运，没有浮点。
- **RVV 和 HVX 的回退都是 scalar**：`xx-pad-config.c` 对这两个架构没有专门分支（RISC-V 没有 `XNN_ARCH_RISCV` 分支，Hexagon 没有 `XNN_ARCH_HEXAGON` 分支），都落到 `:41-42` 的 `#else`，即 `xnn_xx_pad_ukernel_p4__scalar_u16`（`src/xx-pad/xx-pad-p4-scalar-u16.c`，登记于 `xx-pad.inc:15`）。**性能基线就是这个 scalar kernel**（本轮不测）。
- 调用者：`src/operators/constant-pad-nd.c:221`（`.pad_ukernel = xx_pad_config->ukernel`）→ `src/operator-run.c:1122-1159` 的 `xnn_compute_pad_5d`。**生产路径永远以 `rows = 1`、`input_stride = 0`、`output_stride = 0` 调用**（`operator-run.c:1150-1153`），`fill_pattern` 来自 `padding_value`。测试 `test/xx-pad.cc` 才用 `rows ≥ 1` 和非零步长，且在测试器里 `assert(rows != 0)`（`xx-pad.cc:32`）、`assert(input_channels != 0)`（`:40`，我们不要求 `channels ≥ 1`，源在 `channels = 0` 时同样正确，域比测试器大）、`assert(input_stride >= input_channels)`（`:75`）、`assert(output_stride >= pre+ch+post)`（`:90`）；测试输入多分配 `XnnExtraBytes`（`:110-112`）。
- 观察到的语义（测试 `xx-pad.cc:133-165` 逐字节断言）：每行输出 = `pre_padding` 个填充字节 ‖ `channels` 个输入字节 ‖ `post_padding` 个填充字节；第 k 个填充字节 = `fill_pattern` 的第 `k mod 4` 个字节（小端）；行间 `output_stride - 总长` 的空隙不写。

## 2. 源的结构（要保留的算法）

按行的 do-while（`--rows != 0`），每行三段：
1. pre-pad：`l = pre_padding`；`l != 0` 时：16 字节 `_mm_storeu_si128` 循环 → `l&8`：`_mm_storel_epi64` → `l&4`：`unaligned_store_u32` → `l&2`：`unaligned_store_u16` 并 `>>= 16` → `l&1`：一个字节。
2. 拷贝：`c = channels`；16 字节 loadu/storeu 循环；`c != 0`（尾部）：**整向量 loadu（越界读，`XNN_OOB_READS`）**，再按 `c&8`（`storel_epi64`，`unpackhi_epi64`）、`c&4`（`cvtsi128_si32` + `unaligned_store_u32`，`srli_epi64 32`）、`c&2`、`c&1` 逐段写出，输入指针只前进 `c`。
3. post-pad：与 pre-pad 相同。
4. 行尾：`input += input_increment`、`output += output_increment`（`size_t` 回绕算术，`rows=1` 时算出的值不被使用）。

写出的字节集合恰好是每行 `[0, pre+ch+post)`，没有任何越界写；唯一的越界行为是拷贝尾部的整向量**读**。

## 3. 目标设计

目标是新写的 C，风格取 XNNPACK `gen/` 文件，签名、`XNN_OOB_READS` 与源和 scalar 版一致。命名建议 `xnn_xx_pad_ukernel_p4v__rvv_u8v` / `xnn_xx_pad_ukernel_p128__hvx_u128`（命名约定由监督者定，不影响证明）。

**怎样"逐位沿用源的算法"：** 这是纯数据搬运，没有浮点和运算顺序问题。沿用的是：同样的三段结构（pre-pad / 拷贝 / post-pad）、同样的行循环和 `input_increment`/`output_increment` 记法、同样的"向量块 + 尾部"划分、同样的字节相位规则（填充字节 k = pattern[k mod 4]）。向量宽度相关的"二进制分解尾部"（源的 `&8/&4/&2/&1`）在 RVV/HVX 上没有对应物，由 `vl` 或 `vstu_variable` 的字节数直接表达，下面逐条说明。

### 3.1 RVV（VLEN 无关；VLEN 128/256/512 都检查）

LMUL：拷贝用 e8m8（与已批准的 `x8-lut-rvv-u8v` 一致，`vsetvl_e8m8`）；填充用 e32m8 的 splat 再 reinterpret 成 u8m8。草稿（仅示意，定稿要经差分测试后冻结）：

```c
do {
  size_t l = pre_padding;
  if XNN_LIKELY(l != 0) {
    for (size_t w = l >> 2; w != 0; ) {            // whole 32-bit words, keeps byte phase
      const size_t n = __riscv_vsetvl_e32m8(w);
      const vuint8m8_t vf = __riscv_vreinterpret_v_u32m8_u8m8(__riscv_vmv_v_x_u32m8(fill_pattern, n));
      __riscv_vse8_v_u8m8((uint8_t*) output, vf, 4 * n);
      output = (uint8_t*) output + 4 * n;  w -= n;
    }
    if (l & 3) {                                    // 1..3 trailing bytes: pattern bytes 0..(l&3)-1
      const vuint8m8_t vf = ...vmv_v_x_u32m8(fill_pattern, 1)...;
      __riscv_vse8_v_u8m8((uint8_t*) output, vf, l & 3);
      output = (uint8_t*) output + (l & 3);
    }
  }
  size_t c = channels;                              // copy: vl-agnostic, no over-read
  while (c != 0) {
    const size_t n = __riscv_vsetvl_e8m8(c);
    const vuint8m8_t vx = __riscv_vle8_v_u8m8((const uint8_t*) input, n);
    __riscv_vse8_v_u8m8((uint8_t*) output, vx, n);
    input = (const uint8_t*) input + n;  output = (uint8_t*) output + n;  c -= n;
  }
  /* post-pad: same as pre-pad with r = post_padding */
  input  = (const void*) ((uintptr_t) input  + input_increment);
  output = (void*)       ((uintptr_t) output + output_increment);
} while (--rows != 0);
```

要点与理由：
- **字节相位**：`vsetvl` 的 `vl` 是 RVV 1.0 三段模型下的非确定值，可能不是 4 的倍数。所以填充循环按 32 位字计数（`vl32 = vsetvl_e32m8(w)`，写 `4*vl32` 字节，且 `4*vl32 ≤ VLMAX_e8m8 = VLEN`，不超过 u8m8 容量），每块写的字节数恒为 4 的倍数，相位不会漂移；最后 1..3 字节取 pattern 的前 `l&3` 个字节，与源的 `&2`、`&1` 段结果相同。
- **不用 `vse32`**：输出地址是任意字节地址，RVV 1.0 允许对未对齐的 EEW=32 单步访问抛 misaligned 异常，而源/scalar 用的是 `unaligned_store_*`。所以用 `vse8` 字节存储，向量由 `vreinterpret` 得到。
- **不用预先 splat（hoist）**：源把 `vfill_pattern` 提到 do-while 之前。RVV 里 splat 的 `vl` 要跟着本次 `vl` 走；提到循环外就要依赖 "`vsetvl(SIZE_MAX)=VLMAX`"（三段模型的第三段），合同里只给 `1 ≤ vl ≤ min(avl, N)`。为了不给证明增加依赖，在循环内按 `n` splat（每块多一条 `vmv.v.x`）。这是对源的一处结构差异，写进报告。
- **拷贝尾部不再整向量越界读**：目标读 `channels` 字节，源（SSE2）最多多读 15 字节。目标的前置条件弱于源，所以 x86 对 RVV 这一对的越界读条件由源决定（见第 8 节 C-xp-3）。
- 同一份 lowered 代码要在 VLEN 128/256/512 下各出一个 goal；RVV 合同库有三份 `rvv_contracts_vlenXXX.h`。

### 3.2 HVX（`hexagonv67+hvxv66+hvx_length128b`，`__HVX_LENGTH__ = 128`，QEMU 7.2 `-cpu v67`）

```c
const HVX_Vector vfill_pattern = Q6_V_vsplat_R(fill_pattern);       // hoisted, like the source
do {
  size_t l = pre_padding;
  if XNN_LIKELY(l != 0) {
    for (; l >= 128; l -= 128) { *((HVX_UVector*) output) = vfill_pattern; output = (uint8_t*) output + 128; }
    if (l != 0) { Q6_V_vstu_variable(output, l, vfill_pattern); output = (uint8_t*) output + l; }
  }
  size_t c = channels;
  for (; c >= 128; c -= 128) { const HVX_Vector vx = *((const HVX_UVector*) input); input = ... + 128;
                               *((HVX_UVector*) output) = vx; output = ... + 128; }
  if XNN_UNLIKELY(c != 0) { const HVX_Vector vx = *((const HVX_UVector*) input);   // whole-vector over-read
                            Q6_V_vstu_variable(output, c, vx); input = ... + c; output = ... + c; }
  /* post-pad: same as pre-pad */
  ...
} while (--rows != 0);
```

- 128 是 4 的倍数，整向量块不改变字节相位；尾部 `n` 字节取 splat 向量前 `n` 字节，相位正确。这里 HVX 的向量块 + 尾部结构与源（SSE2 的 16 字节块 + `&8/&4/&2/&1` 尾部）一致，只是尾部一次 `vstu_variable` 代替四段分解。
- 拷贝尾部和源一样整向量越界读，范围最多 127 字节，由 Hexagon 的 `XNN_EXTRA_BYTES = 128` 保证（`include/xnnpack.h:24-33`，与 C-011/C-016 同类）。

### 3.3 HVX 是否可行

**可行，依据：**
- 只用整数/字节/搬运指令：`Q6_V_vsplat_R`、`HVX_UVector` 的未对齐载入/存储、`Q6_V_vstu_variable`。没有浮点、乘法，不涉及 qf32。
- 这四类在统一库 v1.6.6 `hvx/hvx_contracts.h` 里都已有合同：`qcp_p_Q6_V_vsplat_R`、`qcp_p_load_HVX_UVector_uint8_t`、`qcp_p_store_HVX_UVector_uint8_t`、`qcp_p_Q6_V_vstu_variable`（`1 ≤ n ≤ 128 ∧ n ≤ m`）。库的 `HVX-REPORT.md` 记录：差分测试在 QEMU 7.2 `-cpu v67` 通过，与 11.1.3 的 v68–v73 逐字节一致，`vstu_variable` 的行为用 XNNPACK polyfill 的原函数体实际执行过。
- 可参考 `w06-e2-x8lut`（HVX 整数字节 kernel，含 `HVX_UVector` 整向量越界读尾部和 C-011 类条件）。
- 需要在第二阶段确认的小点（不是阻塞）：(i) 库的差分测试对 `vstu_variable` 是否覆盖非对齐地址（本 kernel 里 `output` 任意字节地址）；(ii) `qcp_p_store_HVX_UVector_uint8_t` 在 `undef_full(a0, m)` 形式下 m 必须取行窗口剩余字节数（见第 7 节风险 3）。(i) 如果库没覆盖，写进 REQUEST-INTRINSIC 请库维护者补用例。

## 4. 两个目标各自是一次迁移
按 ADDENDUM 第 8 条：xx-pad → RVV 和 xx-pad → HVX 算两次迁移，分别证明、分别报告。x86 源只证一次（同一份 lowered 程序，同一份函数体证明，合同相同），两个 `equivalent` 定理共用。

## 5. 包结构与复用
v2 布局（`w01-v2-template/work/f32-vadd-v2/`），建两个包：`xx-pad-rvv`、`xx-pad-hvx`（x86 部分的 lowered 单元、Coq 观察模型和函数体证明在两包之间保持逐字节相同，各自复制，ledger 记哈希）。
- `w06-e2-x8lut`（`pkg-v3`）：HVX 整数字节的包结构、`check.py` 里 HVX 的 lowering 调用、门禁（调用闭包、`Print Assumptions`、非空性见证、合同逐字比较、差分测试重跑）、RVV 的 e8m8 + vsetvl 写法。**预计复用约 60%（脚手架和门禁），kernel 证明本身不复用。**
- `build/e1-codex-20261111/c17-x32-packw`：只写部分位置的 store 窗口、"空隙不能被 `undef` 吃掉"的处理方式和 PWMap 式的有序写入模型。**预计复用思路约 30%，代码基本需重写**（我们的窗口比 packw 简单：每行一个连续窗口）。
- `w01-v2-template`：包结构模板、`check.py` 骨架。
- 统一库 v1.6.6：x86（`qcpo__mm_*` 字节版，`VEKTO_X86_BYTES_UCHAR`）、common（`unaligned_store_u16/u32`，原函数体差分）、RVV（三个 VLEN）、HVX。
- x86 一侧 lowering 探路结果：规则工具 v1.21.0（`rvv_ptr_lower.py` sha256 `431eba80…292c37c`，**注意仓库里该文件目前相对 HEAD 有未提交修改，第二阶段按监督者指定的版本钉哈希**）对 `xx-pad-p16-sse2-u16.c` 用 `--isa x86` **一次通过，0 拒绝，31 处改写**（R31×22、R29×4、R15×2、R21×2、R32×1；其中 R15 把 `while (--rows != 0)` 改成 `rows -= 1; } while (rows != 0)`）。lowered 单元里出现的 x86 intrinsic：`_mm_cvtsi32_si128`、`_mm_shuffle_epi32`、`_mm_storeu_si128`、`_mm_storel_epi64`、`_mm_loadu_si128`、`_mm_unpackhi_epi64`、`_mm_cvtsi128_si32`、`_mm_srli_epi64`，加 `unaligned_store_u16/u32` 和 `qcp_copy___m128i`。

## 6. 需要的 intrinsic 清单（统一库 v1.6.6 的覆盖情况）

| ISA | intrinsic | 库里有无 | 备注 |
|---|---|---|---|
| x86 | `_mm_shuffle_epi32`、`_mm_storeu_si128`、`_mm_storel_epi64`、`_mm_loadu_si128`、`_mm_unpackhi_epi64`、`_mm_cvtsi128_si32`、`_mm_srli_epi64` | 有（`x86/x86_contracts.h`，字节版 `VEKTO_X86_BYTES_UCHAR`） | `storeu/storel` 的合同是 `undef_full(a0, m)` 的"至少 N 字节"形（Require 要整块窗口，返回剩余 `undef`），见第 7 节风险 3 |
| x86 | **`_mm_cvtsi32_si128`** | **没有**（`grep` 在 `x86/` 全部文件里 0 命中；lowered 单元已出现 `qcpo__mm_cvtsi32_si128(&qcpv_h1, (int) fill_pattern)`） | **缺项，第二阶段开始前需要库维护者补**。建议语义：`r = (a, 0, 0, 0)`，即 4×u32 lane，lane0 = `(unsigned)a`（int→u32 的补码解码），其余 0；对 gcc 真机 `_mm_cvtsi32_si128` 做差分，含 `INT_MIN/INT_MAX/-1/0` 边界。我会按范例格式写 `REQUEST-INTRINSIC.md`（第二阶段开头）。 |
| common | `unaligned_store_u16`、`unaligned_store_u32` | 有（`common/common_contracts.h`，原函数体差分） | |
| RVV | `__riscv_vsetvl_e8m8`、`__riscv_vsetvl_e32m8`、`qcp_p_vle8_v_u8m8`、`qcp_p_vse8_v_u8m8`、`qcp_p_vmv_v_x_u32m8` | 有（三份 `rvv_contracts_vlenXXX.h`） | `vsetvl` 合同要求 `0 < avl`，循环里天然满足 |
| RVV | **`__riscv_vreinterpret_v_u32m8_u8m8`**（`qcp_p_vreinterpret_v_u32m8_u8m8`） | **没有**（库里只有 `u32↔f32`、`u32→i32`、`i16→u16` 的 reinterpret） | **缺项**。建议语义：向量的 32 位小端字节视图，`u8[4*i+j] = (u32[i] >> 8j) & 255`；三个 VLEN 各一份；对 qemu-riscv64 真机在 VLEN 128/256/512 下做差分。 |
| HVX | `Q6_V_vsplat_R`、`HVX_UVector` 载入/存储（uint8_t 形）、`Q6_V_vstu_variable` | 有（`hvx/hvx_contracts.h`） | 见 3.3 的小点（i）（ii） |

**请求汇总（第二阶段一开始就一次写进 `REQUEST-INTRINSIC.md`）：** x86 `_mm_cvtsi32_si128`；RVV `vreinterpret_v_u32m8_u8m8`（三个 VLEN）；视差分覆盖情况可能追加 HVX `vstu_variable` 的非对齐地址用例。如果库不能在合理时间补出 RVV reinterpret，备选是 e8m8 splat 加每字节 `vmv.s.x`/`vslide` 组装 pattern，那会增加指令数并偏离"splat 一次"的结构，不推荐。

## 7. 证明方案与风险

**总体思路：** 定义一个 Coq 参考模型 `xx_pad_rows(rows, ch, pre, post, in_stride, out_stride, pat, I, O0)`（每行窗口 = 填充 ‖ 输入行 ‖ 填充，其余字节保持 `O0`）。三个 kernel（x86 源、RVV、HVX）各自证明"函数体 ⊢ 输出 = `xx_pad_rows(...)`"，`equivalent` 的比较器对两侧输出做逐字节相等（经参考模型传递）。比较的是**整个输出区间**（含行间空隙，初始内容两侧相同，见 C-013 先例），所以"不写出窗口之外"也在证明里。

**风险（按严重程度）：**
1. **`(uintptr_t)` 指针算术与 `size_t` 回绕。** 源和 scalar 都有 `input = (const void*)((uintptr_t) input + input_increment)`，`input_increment = input_stride - channels`；生产调用 `input_stride = 0` 时它在 `size_t` 里回绕。第二阶段第一步用小单元（≤900 s）确认 QCP 2.1.4 怎样处理 `(uintptr_t)` 往返转换和无符号减法回绕。最坏情况：QCP 要求不回绕，那么 spec 只能覆盖 `input_stride ≥ channels ∧ output_stride ≥ pre+ch+post`，**生产调用（`rows=1, stride=0`）就落在域外**，需监督者裁定如何表述（见 9.1）。
2. **do-while 附近的 QCP 前端问题。** 已知 R15/R16 处理了 `--rows`；若 QCP 仍在 do-while 附近崩溃，按 COMMON-RULES 走"人工审核的兼容改写"，不碰规则工具。
3. **输出窗口资源的形状。** `_mm_storeu_si128`、`_mm_storel_epi64`、`unaligned_store_*`、`vstu_variable` 的合同都是"`undef_full(p, m)` 且 `N ≤ m`，返回 `undef_full(p+N, m-N)`"。若把"从当前指针到整块输出末尾"作为 `m` 传入，返回的剩余部分是 `undef`，行间空隙和后续行的初始内容就丢了，无法证明"空隙不变"。需要在每行开头把 `full(O)` 切成「已写前缀 ‖ 本行窗口（full→undef）‖ 后缀（保持 full）」，让合同的 `m` 恰好等于本行剩余窗口。工程量集中在这里（切分/合并引理，一次行内循环不变式，一次行间不变式）。c17 的 store 窗口处理是参考。
4. **尾部的位运算分解。** x86 源的 `c&8/&4/&2/&1`（含 `_mm_srli_epi64` 和 `unpackhi_epi64` 把向量里的字节移到低位再 `cvtsi128_si32`）要证明"逐段写出的字节恰好是 `I[16q .. 16q+c-1]`"。需要 `Z.land`/`Z.shiftr` 的位分解引理（`c = 16q + 8·b3 + 4·b2 + 2·b1 + b0`）和 lane 视图引理（4×u32 ↔ 16 字节，库的 `x86_store_bytes_u`）。这是 x86 函数体证明里最重的一块。参考 PROOF-GUIDE 里 `lia` 与 `div_mod` 的坑。
5. **`_mm_unpackhi_epi64(vdata, vdata)` 的重复实参**：规则工具 R21 已把重复实参改成临时变量，探路已通过，风险低。
6. **RVV 的 `vl` 非确定性：** 填充循环和拷贝循环的终止、窗口大小都依赖 `1 ≤ vl ≤ min(avl, VLMAX)`，不依赖具体取值，应能证明；`4*vl32 ≤ VLMAX_e8m8` 要在三个 VLEN 下分别满足（`vl32 ≤ VLEN/4`）。
7. **QCP 缺陷 B1：** 全部向量都经指针形式（规则工具 X-C），不触发；交包前按要求用 `w18-qcp-byvalue-audit/work/tools/scan_goal.py` 扫描并写进 REPORT。
8. **行数 `rows` 的 do-while 和 `rows = 0`：** `rows = 0` 时 `--rows` 回绕成 `SIZE_MAX`，源和目标都会无限写，属于 C 未定义行为/测试里 `assert(rows != 0)`，入条件（C-xp-1）。

## 8. 预计登记的条件（编号待监督者分配；spec.c 里一律 `[VEKTO-C-xxx] candidate`，英文）

| 暂名 | 内容 | 依据 | 来源类别 |
|---|---|---|---|
| C-xp-1 | `rows ≥ 1` | 测试器 `xx-pad.cc:32` 的 `assert(rows != 0)`；`operator-run.c:1150` 恒为 1；do-while 对 0 回绕 | 只有 assert |
| C-xp-2 | `rows ≥ 2` 时 `input_stride ≥ channels` 且 `output_stride ≥ pre+channels+post`（`rows = 1` 无条件，步长值不被使用——若 QCP 不能建模回绕则改为统一要求，见风险 1） | 测试器 `xx-pad.cc:75`、`:90` 的 `assert`；运算符生产调用 `rows = 1`、步长 0 | 只有 assert |
| C-xp-3 | 输入数组可读 `(rows-1)·input_stride + round_up(channels, 16)` 字节（x86 源；SSE2 尾部整向量读）；HVX 对用 `round_up(channels,128)`；RVV 对不需要额外字节，沿用源的条件 | `include/xnnpack.h:24-33`：`XNN_EXTRA_BYTES` = 16（x86）/ 128（Hexagon）；测试输入多分配 `XnnExtraBytes`（`xx-pad.cc:110-112`）；同 C-011/C-016/C-026 | XNNPACK 运行时强制（API 约定，同族） |
| C-xp-4 | 输入、输出缓冲区不重叠，并且输出各行窗口互不重叠（后者由 C-xp-2 的 `output_stride ≥ 总长` 推出）。**不是 C-018 的适用对象**：C-018 的前提是"XNNPACK 测试里测过原地调用"，而 `test/xx-pad.cc` 没有 in-place 用例（`grep -i inplace` 0 命中）；`xx-pad` 的输入输出布局不同，原地调用没有意义。所以把它作为独立条件申请，来源类别是"我们自己的选择"。 | 若输入输出重叠，SSE2（整向量先读后写）和目标（分块 vl）的结果可能不同，这是一个**候选反例类**（L1 流程：XNNPACK 不会传入重叠缓冲区，测试也没有）；第二阶段会在 C/QEMU 级复现一个最小例子再登记 | 我们自己的选择；候选反例 |
| M-xp-1 | `(int) fill_pattern`（uint32→int，值 > `INT_MAX` 时）按 GCC/Clang 补码回绕解码 | C11 6.3.1.3p3 实现定义行为，同 `M-ustride` 先例 | 建模选择 |
| G | 环境前提进 `ledger.json`：x86 = SSE2，`MXCSR`/DAZ/FTZ 与本 kernel 无关（整数）；RVV：不涉及 `frm`；HVX：`__HVX_ARCH__ = 66`（或库使用的 68，以库为准）、`__HVX_LENGTH__ = 128` | COMMON-RULES 第 7 条 | 全局前提 |

**不涉及：** NaN（C-017/017b 不适用，整数）；FMA/求和顺序不适用。观察关系：整个输出字节数组逐字节相等，初始内容两侧相同（C-013 先例），不放宽。

## 9. 需要监督者裁定的设计点（带推荐）

1. **生产调用 `rows=1, stride=0` 是否必须落在域内？** 推荐：必须。做法：C-xp-2 写成 `rows == 1 ∨ (strides ≥ …)`，若 QCP 不能建模回绕再回头报告。备选：只覆盖 `strides ≥ …`（测试器域），论文里写明生产路径的 stride=0 只在 `rows=1` 时出现，未被覆盖。
2. **观察范围：整输出区间（含空隙）vs 只比较写入窗口。** 推荐：整输出区间，理由是"目标不得写出窗口之外"正是向量尾部最容易出错的地方，且是 pad 算子的本质性质；代价是第 7 节风险 3 的切分/合并引理。备选：只比较各行窗口，工作量小一些，但要在报告里说明未证明空隙不变。
3. **RVV 目标的结构偏离是否可接受：** 拷贝循环用 `vl` 自然尾部（不整向量越界读、没有 `&8/&4/&2/&1` 分解）；填充循环在内部按 32 位字 splat、不 hoist。推荐：接受，理由是 RVV 的向量长度无关编程模型没有二进制分解尾部，且这两处都不改变任何输出字节，目标的读范围是源的子集。备选：把源的 SSE2 逐段尾部抄成固定宽度 RVV 代码，会破坏 VLEN 无关性，不推荐。

## 10. 工作量估计（第二阶段；不含需要监督者运行的 >2 小时命令）

| 项 | 估计 |
|---|---|
| REQUEST-INTRINSIC（2–3 条）与等待库维护者 | 写 0.2 天；等待不计 |
| 目标生成、QEMU（RVV 三个 VLEN、HVX v67）对 scalar 与 x86 源的差分、冻结（含失败尝试记录） | 0.5 天 |
| QCP 前端探路（风险 1、2）、lowering 组装、bridge 合同、观察模型 `xx_pad_rows` | 0.7 天 |
| x86 源函数体证明（行循环、三段、位分解尾部、窗口切分） | 1.5–2 天 |
| RVV 目标函数体证明（三个 VLEN 各一份 goal，证明共用） | 1 天 |
| HVX 目标函数体证明 | 0.8 天 |
| 两个包的 bridge/equivalent、`check.py`（六项最低门禁）、ledger、原版不等价结论（重叠输入的候选反例在 C/QEMU 级复现）、扫描、整包从空目录复检 | 1 天 |
| 合计 | 约 5–6 个工作日；证明的墙钟时间主要受整核 QCP 符号执行（源代码约 120 行，预计远小于 w06 的 AVX2 单元）和三个 VLEN 的 Coq 编译影响 |

预期会另交监督者运行的长命令：整核 QCP（若单次 > 2 小时），到时写进 REPORT。

## 11. 清单：第二阶段的第一批动作（审完后）
1. `REQUEST-INTRINSIC.md`（x86 `_mm_cvtsi32_si128`、RVV `vreinterpret u32m8→u8m8`，视情况 HVX vstu 非对齐用例）。
2. 小单元 QCP 探针（≤900 s）：`(uintptr_t)` 往返与 `size_t` 回绕，do-while + `rows -= 1`。
3. 冻结 x86 源哈希、RVV/HVX 目标草稿 → QEMU 差分 → 冻结。
4. 原版结论：x86 源 vs scalar p4 的差分（含重叠输入、`rows>1`）。

## 附：本阶段留在 `work/` 里的文件
- `scratch/impl/xx-pad-p16-sse2-u16.c`：源的逐字节拷贝（sha256 与 XNNPACK 一致）。
- `scratch/lower-x86b/`：规则工具 v1.21.0 `--isa x86` 的输出（`logs/lower-x86-probe2.log` rc=0，`OK … rewrites=31`）。`scratch/lower-x86/`、`logs/lower-x86-probe.log`（空）是上一次被中断的探路，不作证据。
- 外部查询：没有使用 WebFetch/WebSearch。
