# W37 PLAN：E2-18 x8-packw-gemm-goi（x86 AVX2 源 → RVV + HVX 目标）

状态：**第一阶段（只写 PLAN）完成，已停。** 没有生成目标代码，没有开始证明，没有改仓库任何文件。
本阶段做过的"探路"只有三个一次性小程序（`probes/`，不是目标代码、不进任何包），用来回答"HVX 指令是否够用 / RVV 段访存是否能表达这个布局 / 源 kernel 的写入足迹到底是什么"。结果和哈希见第 9 节。

## 0. 先要监督者裁定的一件事：这个 kernel 没有被任何 config 注册

| 事实 | 位置（XNNPACK `867d5a34`） |
|---|---|
| 源 kernel 只出现在算子清单 `x8-packw.inc`，被 `test/x8-packw.cc`、`bench/x8-packw.cc` 通过 `#include` 清单展开使用 | `src/x8-packw/x8-packw.inc:24`（`XNN_UKERNEL(xnn_arch_x86_avx2, xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2, 8, 8, 1, 8, 1)`）；`test/x8-packw.cc:31-37`；`bench/x8-packw.cc:15-22`；构建清单 `cmake/gen/avx2_microkernels.cmake:429` |
| **任何 config 都不引用 `x8c8__avx2`**（`grep xnn_x8_packw_gemm_goi_ukernel_x8c8 src/configs` 为空；整个 `src/` 除生成文件自身外没有调用者） | — |
| x8-packw 在 config 里只有 `f32_qc8w_gemm_config` 用：x86 AVX2 分支用 `x16__scalar_u2`（`gemm-config.c:2046`），AVX-512 用 `x32__scalar_u2`（:2035），ARM 用 `x8`/`x4__scalar_u2`（:1940/:1948），**其他架构（RISC-V、Hexagon 都落在这里）用 `x4__scalar_u2`**（`gemm-config.c:2135-2140` 的 `#else`） | `src/configs/gemm-config.c` |
| 这些 scalar kernel 是 `kr = 1` 的布局（`x8-packw.inc:10-19`：`nr, kr=1, sr=1`），**与 x8c8（`kr = 8`）布局不同**；x8-packw 里没有 `kr = 8` 的 goi scalar kernel（只有 gio 的 `x8c8__scalar`，`x8-packw.inc:21`，输入布局不同）。`kr = 8` 的 goi scalar 参考存在于 `src/qs8-packw/gen/qs8-packw-x8c8-gemm-goi-scalar.c`（带 ksum/izp，属 qs8-packw 族）；测试用的参考是 `xnn_pack_qs8_gemm_goi_w`（`test/packw-microkernel-tester.h:105-160`） | — |

对计数的影响：
- E2-COMMON 的前提是"x86 有成熟 SIMD 实现并被 config 注册，RVV/HVX 回退 scalar"。本 kernel **不满足第一半**：它是一个只被单元测试和基准测试覆盖的 x86 实现，目标 ISA 的"回退 scalar"也不是同一个布局，所以**性能基线（ledger 里要记的 scalar kernel）没有同布局对象**；若要记，只能写"无同布局 scalar kernel；最近的是 `qs8_packw_gemm_goi_ukernel_x8c8__scalar`（有 ksum）和 `x8_packw_gemm_goi_ukernel_x4__scalar_u2`（kr=1，config 实际回退）"。
- 计数口径（ADDENDUM 第 8 条）：它做成之后算 RVV 一次、HVX 一次，共 **2 次迁移**，但应在报告里**单独标注"源未被 config 注册"**，不与"config 回退 → 原生"的迁移混算。
- 同族变体（逐个列出，不当独立算子）：goi 的 x86 实现一共 8 个——`x8c8__avx2`、`x8c8__avx2_prfm`、`x16c8__avx2`、`x16c8__avx2_prfm`、`x8c8__avx256skx`、`x8c8__avx256skx_prfm`、`x16c8__avx256skx`、`x16c8__avx256skx_prfm`（`x8-packw.inc:24-34`），**本 worker 只做 `x8c8__avx2`**。`_prfm` 只多一条预取，对布局无影响；x16c8 是 nr=16。
- **推荐**：继续做（数据重排核心、工作量中等、对 RVV/HVX 都有新内容：RVV 的段访存、HVX 的 `vshuff` 网络），但在最终计数里标注。若监督者更希望换成已注册的同类（`qs8_packw_gemm_goi_ukernel_x8c8__avx2_madd`，`gemm-config.c:5449/5468`，多了 ksum/izp 与偏置修正），也可以：本 kernel 的布局证明可以整块复用，增量只是 ksum 累加。

## 1. 源 kernel（逐字节放进 `impl/`，不改）

- 文件：`src/x8-packw/gen/x8-packw-x8c8-gemm-goi-avx2.c`（由模板 `src/x8-packw/kr-avxvnni.c.in` 生成），sha256 `9d1bd7a8…e5dc3`（全值 `9d1bd7a84e6362510c7a2c23c204b5677d2d5d4d88947254b9333502b67e5dc3`），`XNNPACK@867d5a34`。依赖的头文件：`src/xnnpack/unaligned.h`（sha256 `87614bc5…2e6`，内含 `unaligned_load_u64`，是带 C 函数体的辅助函数）、`common.h`、`packw.h`。
- 签名：`xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2(g, nc, kc, nr, kr, sr, const int8_t* weights, const uint32_t* bias, const void* scale, int8_t* packed_weights, size_t extra_bytes, const void* params)`；`scale` 不使用；**没有 `XNN_OOB_READS`**（源不越界读，目标也必须精确读）。
- 断言（第 48-56 行）：`g != 0`、`nc != 0`、`kc != 0`、`nr == 8`、`kr == 8`、`sr == 1`、`weights != NULL`、`packed_weights != NULL`、`params != NULL`。
- 结构（`do { ... } while (--g != 0)`）：
  - 每个 8 行块（`n >= 8`，主循环）：先写 8 个 u32 偏置头（`bias != NULL` 时 `loadu/storeu` 32 字节并 `b += 8`；否则写 32 字节零），`out += 32`；然后 k 方向三级：`k >= 32`（8×32 字节，`unpacklo/unpackhi_epi64` + `permute2f128` 做 8 行×4 个 8 字节组的转置，每次写 256 字节）、`k >= 8`（8×8，`set1_epi64x(unaligned_load_u64(w_i))` + `blend_epi32`，每次写 64 字节）、余 1..7（`safe_load_u64(w_i, k)` 逐字节拼出零填充的 u64，写 64 字节）；块尾 `out += extra_bytes`，`w0 = w7`。
  - NC 余 1..7（`n != 0`）：8 个行指针按 `n` 钳位到最后一个有效行（复制最后一行，第 199-230 行附近），偏置：`bias != NULL` 时只逐字复制 `n` 个字（`((uint32_t*) out)[nb] = b[nb]`），`bias == NULL` 时仍写满 32 字节零；k 方向三级与主循环逐行相同（代码重复了一份）；块尾 `out += extra_bytes`。
  - 组尾 `weights += nc * kc`；`bias` 指针不重置，跨组连续（偏置是 `[g][nc]`）。
- 输出布局（用 `probes/x86_footprint.c` 在 2640 组参数上对原版实测核对，0 不一致）：每组每个 8 行块 = `32` 字节偏置头 + `ceil(kc/8)` 个 64 字节小块，小块 `kb` 的第 `n` 行第 `j` 字节 = `w_n[kb*8+j]`（`k >= kc` 补 0，`n` 超出有效行数时取最后有效行）；块之间跳过 `extra_bytes` 字节（不写）。**源没有写的字节只有两类：`extra_bytes` 间隙，以及 `bias != NULL` 且 NC 余数块里偏置头的第 `n..7` 个字（共 `4*(8-n)` 字节）。** 权重部分没有"填充槽"问题（与 c17 不同：c17 的奇数尾通道槽是被跳过的，这里的填充行和填充字节都被显式写入）。

## 2. 目标思路（算法逐位沿用源）

沿用的东西：布局公式、`g` / NC 主循环 / NC 余数块的三层结构、行指针钳位（原样复制那 7 条 `if` 语句）、`bias` 指针推进规则、断言列表、`extra_bytes` 跳过、**写入足迹与源完全一致**（包括偏置头第 `n..7` 字不写、`extra` 间隙不写）。这样 `outputs_related` 可以直接取"整块输出缓冲区逐字节相等"，**不需要放宽观察关系**（不存在 c17 那种需要 R 条件的填充槽差异）。
改变的东西只有"一个 8 行块内转置 k 方向数据"这一步用目标 ISA 的指令表达，源的 8×32 / 8×8 / 余数 三级在目标里按各自向量长度重新划分。

### 2.1 RVV 目标（VLEN 无关，LMUL 说明）
- 观察：布局就是"把每行的 8 字节组当作一个 64 位元素，做 8 行 → 8 个字段的段转置"，RVV 有一对天然的指令：每行一条 `vlseg8e8`（段载入：元素 `i` 的 8 个字段 = `w_n[8i..8i+7]`）加一条跨步段存储 `vssseg8e8`（元素 `i` 的 8 个字节写到 `out + 8n + 64*i`，步长 64）。**EEW 取 8，所以访问粒度是字节，没有对齐问题**（`weights` 的行起点 `w0 + n*kc`、`out` 起点都可以是任意字节地址；用 e32/e64 元素会引入"非自然对齐元素可能 trap"，已排除）。
- 每次迭代：`vl = vsetvl_e8m1(groups)`（`groups = k / 8` 剩余的 8 字节组数），对 8 行各做一次 `t = vlseg8e8_v_u8m1x8(w_i, vl); vssseg8e8_v_u8m1x8(out + 8*i, 64, t, vl); w_i += 8*vl;`，然后 `out += 64*vl; groups -= vl`。这一个循环**同时替代**源的 8×32 和 8×8 两级（向量长度决定每次处理几个 8 字节组）。LMUL = 1（段存取的 `NF = 8` 要求 `NF*LMUL <= 8`），VLEN 128/256/512 下每次迭代分别最多 16/32/64 个 8 字节组。
- k 余数（1..7 字节）：对每行 `z = vmv_v_x_u8m1(0, 8); v = vle8_v_u8m1_tu(z, w_i, r); vse8_v_u8m1(out + 8*i, v, 8)`（只读 `r` 个字节，其余字节保持 0，写 8 字节），与 `safe_load_u64` + 8 字节存储的结果逐字节相同。需要 `vl = 8 <= VLMAX(e8m1)`，三种 VLEN 都成立。
- 偏置头：`bias != NULL`：`vl = vsetvl_e8m2(32)`（VLEN ≥ 128 时恰为 32，不落入 vsetvl 的非确定区间），`vle8_v_u8m2(b, 32)`、`vse8_v_u8m2(out, 32)`（逐字节复制，与源的 `loadu/storeu` 位等价；偏置本身是 `const uint32_t*`，读取自然对齐，写入按字节无对齐问题）；NC 余数块 `bias != NULL` 时 `vl = 4*n` 字节（写 `4n` 字节，其余 `4(8-n)` 字节不动，足迹与源一致）；`bias == NULL`：`vmv_v_x_u8m2(0, 32)` + `vse8_v_u8m2`（余数块同样写满 32 字节）。
- 行指针钳位后，主块与余数块的 k 方向代码完全相同；源里是复制粘贴的两份。目标里**推荐用一个 `static XNN_INLINE` 辅助函数**（参数全是指针和整数，没有向量形参，不触发工具的 VECPARAM/B1 问题）承载 k 方向三步，使 QCP 单元缩小一半。这是目标代码（新代码）的结构选择，不是对源的改写；请监督者确认可接受（如不同意，则复制两份，证明量翻倍）。
- 差分对象：目标 vs x86 源（本机直接运行）逐字节、vs `xnn_qs8_packw_gemm_goi_ukernel_x8c8__scalar`（`params = {izp 0}`，`bias` 为 int32）、vs 我自己的布局参考（`probes/x86_footprint.c` 里那一份）；VLEN 128/256/512；`g` ∈ {1,2,3}、`nc` ∈ 1..24+、`kc` ∈ 1..260（含 8、32、VLMAX·8 的边界）、`extra_bytes` 多种、`bias` 有/无、输出预填哨兵字节（核对足迹）。

### 2.2 HVX 目标（整数，可行，见第 3 节）
- 主级（`k >= 128`）：对 8 行各做一次 128 字节非对齐载入（`HVX_UVector`），用 4 级 `Q6_W_vshuff_VVR`（Rt = 8、16、32、64；每级 4 条，共 **16 条** vshuff；`lo/hi` 拆分后寄存器重命名）把 8 行 × 16 个 8 字节组转置成 8 个输出向量，再 8 次 128 字节非对齐存储（`out[0..1023]`）。网络由 `probes/vshuff_search.py` 在库里 `hvx_vshuff` 的语义模型上搜出，并用 `probes/hvx_transpose_probe.c` 在 qemu-hexagon 7.2 `-cpu v67` 和 11.1.3 `-cpu v73` 上实跑验证：1024 字节全部正确（第 9 节）。
- 次级（`8 <= k < 128` 的 8 字节组）：源的 8×8 级，用标量 u64（`unaligned_load_u64` / `unaligned_store_u64`）逐行搬运；余数（1..7 字节）用源里的 `safe_load_u64`（**原样沿用同一个静态函数**）再 u64 存储。这两级是标量的——因为 HVX 没有掩码/越界安全的向量载入（`Q6_V_vmem` 条件载入未在库里，QEMU 对条件载入的忠实度也没有探过），而源本身不越界读，目标也不能越界读。这是**一个需要监督者知情的设计取舍**：HVX 只加速 `k >= 128` 的整块，`k < 128` 时与源的 8×8 / 余数级结构相同、不去向量化也没有改写算法。备选（更向量化但更复杂）：用 `vstu` 部分存储配合"先把行尾拷进对齐局部缓冲再整向量载入"（W06 的 `vtail` 做法），代价是局部数组规则和更多 VC；我不推荐。
- 偏置头：用库里已有的 `unaligned_store_u32` 逐字复制（`b != NULL`：8 个字或余数 `n` 个字；`b == NULL`：8 个零字），不用向量。
- 环境前提：`__HEXAGON_ARCH__=67`，`__HVX_ARCH__=66`，`__HVX_LENGTH__=128`（QEMU 7.2 v67）；另在 QEMU 11.1.3 v73 复核（`__HVX_ARCH__=73`）。

## 3. HVX 是否可行及依据
- 判据（ADDENDUM 第 7 条）：只用整数、字节、数据搬运指令。本目标用到的 HVX 指令只有：`vmemu` 载入/存储（库里是 `HVX_UVector`）、`vshuff`（`Q6_W_vshuff_VVR`）、`Q6_V_lo_W`/`Q6_V_hi_W`——**全部已在统一库 `intrinsics-v1.6.6/hvx/hvx_contracts.h`**，且 `hvx/CROSSCHECK.md` 里 `vshuff` 已对 261 个 Rt 取值做过逐字节差分。没有乘法、浮点、qf32，不触及 QEMU 的限制。
- 实测：`probes/logs`（`logs/hvx_probe_transpose.log`）——7.2 `v67`：`mismatching bytes: 0 of 1024`，11.1.3 `v73`：同；编译用 `zig cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv66+hvx_length128b`（v67）与 `hexagonv73+hvxv73+hvx_length128b`（v73）。
- 一个我先踩到的坑（记录，避免 phase 2 重复）：第一版探针用 3 级（Rt = 8/16/32，共 12 条）失败（768/1024 字节错）。原因：库里 `vshuff` 的语义是"两向量之间在块大小 `off` 上做 2×2 块转置"（不是顺序交错），3 级只能把行号 3 位与字节组号低 3 位互换，输出要求的 `kb0` 位还需要再经一次 Rt=64 级才能到位，所以最小网络是 4 级 16 条。这与 `hvx_vshuff_stage` 的 Coq 定义一致，`vshuff_search.py` 用同一模型搜出。
- 证明里网络的正确性不需要 1024 字节逐点展开：`vshuff` 对固定 Rt 是与数据无关的置换（Coq 里是 `hgen 128 (fun k => Znth …)`），在"标签向量"上计算一次得到置换，再用一个"对 `map` 交换"的参数化引理推广到任意输入——工作量是一个引理加一次 `vm_compute`。

## 4. 需要的 intrinsic 清单（缺项一次列全；你不能写库，所以这里是给库维护者的请求草案）

当前库 `intrinsics-v1.6.6`（SHA256SUMS 的 sha256 `27623ca9…`）已有的我会直接用，不重复列。

### 4.1 x86（源，AVX2；X-C 出参形式 `qcpo_*`）——库里**缺**
| intrinsic | 用在 | 建议语义（lane 函数） | 备注 |
|---|---|---|---|
| `_mm256_unpacklo_epi64(a,b)` | 8×32 级，8 次/块 ×2 块 | 每个 128 位通道：`[a.q0, b.q0]` | 库只有 128 位的 `_mm_unpackhi_epi64`，没有 `lo`，也没有 256 位版 |
| `_mm256_unpackhi_epi64(a,b)` | 同上 | 每个 128 位通道：`[a.q1, b.q1]` | |
| `_mm256_permute2f128_si256(a,b,imm)` | 8×32 级，8 次 | 低 128 位 = 按 `imm[1:0]` 选 `{a.lo,a.hi,b.lo,b.hi}`，高 128 位按 `imm[5:4]`；`imm[3]`/`imm[7]` 置零标志 | 源只用 `0x20`（`_MM_SHUFFLE(0,2,0,0)`）和 `0x31`（`_MM_SHUFFLE(0,3,0,1)`）；建议给通用合同（imm 为参数），库已有 `insertf128`/`extractf128` 的先例 |
| `_mm256_set1_epi64x(x)` | 8×8 级和余数级，每行一次 | 4 个 64 位 lane 都等于 `x`（位模式） | 库只有 128 位的 `_mm_set1_epi64x` |
| `_mm256_blend_epi32(a,b,imm)` | 8×8 级和余数级，每块 6 次 | lane `i`（32 位）：`imm[i] ? b[i] : a[i]` | 源只用 `0x0C`、`0x30`、`0xC0` |
| 通用辅助 `unaligned_load_u64(const void*)` | 8×8 级，每块 8 次 | 返回 `address` 处 8 字节的小端 u64 | **带 C 函数体的辅助函数**（`unaligned.h:107`），按裁定 6 + 门禁第 6 条：库只给合同，差分测试要执行原函数体。库的通用辅助里目前只有 `unaligned_store_u16/u32` |
已有可直接用：`_mm256_loadu_si256`、`_mm256_storeu_si256`、`_mm256_setzero_si256`、`qcp_copy___m256i`。
另：`safe_load_u64` 是**源文件内定义的 `static inline` 函数，带循环**，不是 intrinsic：要证明函数体（按 COMMON-RULES 第 4 条），不进库。

### 4.2 RVV（目标）——库里**缺**
| intrinsic | 用在 | 建议语义 | VLEN 要求 |
|---|---|---|---|
| `__riscv_vlseg8e8_v_u8m1x8(const uint8_t* base, size_t vl)` | 主循环，每行一次 | 返回 8 个字段，字段 `f` 的 lane `i`（`i < vl`）= `mem[base + 8*i + f]`，`vl` 之后任意值；读 `8*vl` 字节 | 128/256/512；`vl <= VLMAX(e8m1) = VLEN/8` |
| `__riscv_vssseg8e8_v_u8m1x8(uint8_t* base, ptrdiff_t bstride, vuint8m1x8_t v, size_t vl)` | 主循环，每行一次 | `i < vl, f < 8`：`mem[base + i*bstride + f] = v.field[f].lane[i]`；其余内存不变（**稀疏写**，片宽 8 字节、步长 64） | 同上 |
| 稀疏段存储的资源形状与**拼接引理** | 同上 | 与 v1.6.3 的 `rv_sparse_undef/full` 同类，但片宽为参数（这里是 8）。需要一条库引理：8 个行基址 `out + 8n`（`n < 8`）、步长 64、`vl` 片、片宽 8 的 8 份稀疏资源 ⊢ 一整段连续 `64*vl` 字节，内容为 `[(i, n, j) → 字段 n 的第 i 个 8 字节组第 j 字节]`。QCP 在 8 份交织资源上自己做不出来（c17 的 `QCP-JOIN-FINDING.md` 是 2 份的先例） | 同上 |
| `__riscv_vle8_v_u8m1_tu(vuint8m1_t maskedoff, const uint8_t* base, size_t vl)` | k 余数，每行一次 | lane `i < vl`：`mem[base+i]`；`vl <= i < vl_cur`：`maskedoff[i]`（尾部不扰动）。`vl_cur` 是当前 `vsetvl` 给出的 vl（8） | 这里 `vl` 参数是余数 `r ∈ [1,7]`，调用前需 `vl_cur = 8` |
| `__riscv_vmv_v_x_u8m1(uint8_t x, size_t vl)` | k 余数 | 前 `vl` 个 lane = `x`，之后任意 | 同上 |
| `__riscv_vse8_v_u8m1(uint8_t* base, vuint8m1_t v, size_t vl)` | k 余数 | 写 `vl` 个字节（库里有 `vse8_v_u8m2/u8m8`，缺 `u8m1`） | |
| `__riscv_vmv_v_x_u8m2(uint8_t x, size_t vl)` | `bias == NULL` 的 32 字节零头 | 同上（`u8m2`） | `vl = 32`，VLEN 128 的 `e8m2` 恰为 32 |
| `__riscv_vsetvl_e8m1` / `vsetvl_e8m2`、`vle8_v_u8m2`、`vse8_v_u8m2` | | **已有** | 注意 `vsetvl_e8m2(32)` 要用确定性分支：`32 <= VLMAX` 时 `vl = 32` |
没有库的话我也可以改用"每行 8 次 `vlse8` + `vsse8`（步长 8 / 64）"，只需要库里没有的 `vlse8_v_u8m1`/`vsse8_v_u8m1`（同样要新增，且 64 对条件下每个 tile 要 128 条指令），不推荐。

### 4.3 HVX（目标）——库里**缺**
HVX 一侧**没有缺项**：`Q6_W_vshuff_VVR`、`Q6_V_lo_W`、`Q6_V_hi_W`、`qcp_p_load_HVX_UVector_uint8_t`、`qcp_p_store_HVX_UVector_uint8_t`、`qcp_p_copy_HVX_Vector`、`unaligned_store_u32` 都已在 `intrinsics-v1.6.6`。缺的只有两个**通用辅助**（与 4.1 共用）：`unaligned_load_u64` 与 `unaligned_store_u64`（`unaligned_store_u64` 在 XNNPACK `unaligned.h` 里有同名同形的函数；HVX 次级用它写 8 字节）。
可选（如果监督者选"HVX 次级也向量化"的备选方案才需要）：`Q6_V_vstu_variable`（已有）。

## 5. 可复用的旧包与预计复用量（估计值，不是测量值）

| 旧包 | 复用什么 | 估计 |
|---|---|---|
| **c17-x32-packw**（`build/e1-codex-20261111/c17-x32-packw/work`） | `PWMap`/`PWOutput` 一类的"输出列表按序写入"fold、几何与地址引理、`LaneLoadBridge` 的思路；稀疏存储拼接的问题记录（`QCP-JOIN-FINDING.md`）；行指针钳位的处理方式 | 结构性引理约 30–40% 可直接改写；元素宽度（x32 → x8）、`kr = 8` 布局、偏置头足迹都要重做 |
| **w06-e2-x8lut**（含 HVX、AVX2 整核分片证明） | v2 包骨架与 `check.py` 门禁（HVX 差分、call closure、witness、B1 扫描）；AVX2 整核的分片证明脚本 `gen_shards.py`、匹配器 `AvxMatch.v`、`Strategy opaque`、`ulimit -s unlimited` 等基础设施；HVX 合同库的使用方式 | 基础设施和门禁约 60–70% 可直接复用；kernel 级内容基本不能复用 |
| **c11-x32-transposec** | 跨步载入的合同与 QCP 处理（本方案用段访存，不用跨步载入，所以只借鉴 `ustride` 约定和 `size_t` 步长问题的经验） | 小于 10% |
| w07/w09/w10/w08 | RVV 三 VLEN 的整核证明流程、`vsetvl` 三段模型的循环不变式写法、`spec.c` 骨架 | 流程约 50% |
| `intrinsics-v1.6.6` | HVX 全部现成；x86 `loadu/storeu/setzero`；RVV `vsetvl`、`vle8/vse8_u8m2` | HVX 100%，x86 约一半，RVV 约三成 |

## 6. 预计登记的条件（`spec.c` 里用 `[VEKTO-C-xxx]` 英文标记；编号沿用，新的用 `C-new-*` 待监督者分配）

| 编号 | 内容 | 依据 / 来源类别 |
|---|---|---|
| 沿用 **C-013** | 两侧输出数组起始内容相同（足迹相同时，整块逐字节比较即可） | 与 W08 同类；我们自己的选择（观察设定） |
| 沿用 **C-024** | `PI + nin <= UINT64_MAX`、`PO + nout <= UINT64_MAX`（指针加偏移不回绕） | C11 6.5.6p8；C 未定义行为 |
| 新 **C-new-1** | `weights`、`bias`（非空时）、`packed_weights` 三个区域两两不重叠 | 源读行时已写过前面的块；XNNPACK 调用者总是把权重打包进独立缓冲区（`src/operators/*` 的 pack 调用）；类同 C-014/C-018，**我们自己的选择（建模限制）**；类型不同（int8/uint32/int8）所以不属于 C-018 的"原地调用" |
| 新 **C-new-2** | 断言列表：`g != 0`、`nc != 0`、`kc != 0`、`nr == 8`、`kr == 8`、`sr == 1`、`weights != NULL`、`packed_weights != NULL`、`params != NULL` | 源第 48-56 行 `assert`；**只有 assert**（`params` 不被使用，但源断言要求非空；目标同样断言） |
| 新 **C-new-3** | 可读/可写范围：`weights` 可读 `g*nc*kc` 字节，`bias` 非空时可读 `g*nc` 个字，`packed_weights` 可写"足迹"字节（每组每块 `32 + ceil(kc/8)*64` 字节，加偏置足迹规则）；`extra_bytes` 跳过的间隙不需要可写 | 源只读精确范围（无 `XNN_OOB_READS`）；这是**合同的 Require 而不是额外条件**，没有放宽 |
| 待核对 **C-new-4**（不一定需要） | 偏置头余数路径 `((uint32_t*) out)[nb] = b[nb]` 是通过 `int8_t*` 转 `uint32_t*` 的存储：`out` 若不是 4 字节对齐，按 C11 6.3.2.3p7 是未定义行为。QCP 不建模对齐，所以证明不需要这个条件；我会在 REPORT 里作为"发现"单列（调用者实际给的缓冲区总是按 `XNN_ALLOCATION_ALIGNMENT` 对齐，且 `extra_bytes` 在 gemm 打包里是 4 的倍数，但这不是 kernel 签名保证的） | C 未定义行为；先不加条件，由监督者决定是否登记 |
| **不需要** | NaN 条件（整数 kernel）；输入域收窄；放宽观察关系 | — |

原版不等价结论：预计**没有**（x86 源与参考布局在 2640 组参数上逐字节一致，包括未写字节保持哨兵值）。若第二阶段发现 x86 源与目标/参考有差异，按 L1 流程处理。

## 7. 证明与包结构计划（第二阶段，需要监督者批准 PLAN 后再动）

1. `impl/`：源原样 + sha256；目标 `x8-packw-x8c8-gemm-goi-rvv.c`、`…-hvx.c`（先写、差分、冻结、记尝试）。
2. 规则工具 `tools/rvv_ptr_lower` v1.21.0：源用 `--isa x86` X-C；RVV 用 `--isa rvv`（VLEN 三份）；HVX 用 HVX 配置。需要先验证工具对本源的接受情况（见风险 R3、R4）。
3. `spec.c`：只含 `equivalent`；`spec/observation.v`：观察 = 整块输出逐字节相等；`proof/bridge/`：布局参考函数 `packw_ref`（输入 `g,nc,kc,extra,weights,bias,初始输出` 输出整块字节表，含足迹规则）+ 三个 kernel 的合同；两个目标各自证明 `kernel = packw_ref`，源也证明 `kernel = packw_ref`，`equivalent` 由传递性得出。
4. 门禁（最低要求六条）、ledger（工具 sha256、库 sha256、配置 sha256、环境前提）、B1 扫描（源 x86 一侧写堆的被调函数都用指针形参）。

## 8. 工作量估计（粗，单位：worker 日；Sonnet 速度；不含库维护者的工作）

| 项 | 估计 | 说明 |
|---|---|---|
| 目标生成 + 差分 + 冻结（RVV） | 0.5 | 段访存已探路通过；尝试记录要写 |
| 目标生成 + 差分 + 冻结（HVX） | 0.5 | 网络已验证；次级标量级照抄源 |
| 源（x86）整核 QCP + 证明 | **2–4** | 最大头：两份 8×32 / 8×8 / 余数级、约 160 次 intrinsic 调用、`safe_load_u64` 的循环证明、`do-while` + 内层 `for` + `if` 的前端风险；w06 的 AVX2 整核（787 VC，QCP 2095 s，32 分片）是量级参照，本源预计 VC 数是它的 2–3 倍，整核 QCP 可能接近 7200 s 限额，需先用小单元摸清规模 |
| RVV 整核 ×3 VLEN | 1–1.5 | 目标短（用 helper 后一份循环）；难点是 8 份稀疏段存储的拼接引理（如果库提供就轻；否则要自证） |
| HVX 整核 | 1–1.5 | 16 次 vshuff 的置换引理 + 标量次级级 |
| `check.py` 门禁、状态、B1 扫描、搬移复检 | 0.5–1 | 沿用 w06/w10 |
| 合计 | **约 6–9 天**（如库/规则工具缺项耗时则更久） | 超过 2 小时的单次命令交监督者运行 |

## 9. 本阶段探路证据（`probes/`、`logs/`；不是目标代码，不进包）

| 文件 | 内容 | sha256（前 16 位） | 结果 |
|---|---|---|---|
| `probes/vshuff_search.py` | 在库的 `hvx_vshuff` 语义模型上搜 k 转置网络 | `2e44e929d1f4d025` | 找到 4 级（Rt=8,16,32,64）16 条的网络；3 级不可能（见第 3 节） |
| `probes/hvx_transpose_probe.c` + `probes/run_probe.sh` | 上述网络的实际指令实现 | `4313da45ef3440b2` / `9cef0b6529227858` | `logs/hvx_probe_transpose.log`（sha `ec0e6d221bafa4f1`）：qemu-hexagon 7.2 v67 与 11.1.3 v73 都是 0/1024 字节错，rc=0 |
| `probes/rvv_seg_probe.c` + `probes/run_rvv_probe.sh` | `vlseg8e8` + `vssseg8e8`(步长 64) 主循环 + `vle8_tu` 零填充余数；行与输出地址故意错位 0..7 字节；`G=37` 组（不是 VLMAX 的倍数）；核对足迹外字节未被改写 | `48171b4036054306` / `8efbd82432e788d5` | `logs/rvv_probe_seg.log`（sha `06499fa906a1de87`）：qemu-riscv64 7.2，VLEN 128/256/512，`bad=0`，rc=0 |
| `probes/x86_footprint.c` | 直接 `#include` 冻结的 x86 源，2640 组参数（`g∈{1,2}`、11 个 `nc`、15 个 `kc`、有/无偏置、`extra∈{0,4,8,12}`），输出预填 `0xA5`，与独立写的布局参考比较，未被参考布局覆盖的字节必须保持 `0xA5` | `b6fa410097830508` | `logs/x86_footprint.log`（sha `60ab953f01c458ea`）：`cases=2640 mismatching=0 cases_with_untouched_bytes=2250`；证实第 1 节的足迹结论 |

探针编译命令：RVV `zig cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O1 -static`；HVX `-target hexagon-linux-musl -mcpu=hexagonv67+hvxv66+hvx_length128b`（v67）与 `hexagonv73+hvxv73+hvx_length128b`（v73）；x86 `gcc -O1 -mavx2 -I probes/stub-include -I XNNPACK -I XNNPACK/include`（`stub-include/pthreadpool.h` 是拷自 `rechecks/repo-v115-backup/stub-include/` 的 9 行桩）。本阶段没有后台进程残留（已核对）。

## 10. 风险

| # | 风险 | 说明与对策 |
|---|---|---|
| R1 | **QCP 在源上崩溃**：`do { for … if … } while (--g != 0)` 正是 PROOF-GUIDE 与 W08 `pK6.c` 记录的"外层 do-while + 内层 for 带 Inv，后接 `if`"段错误形状；c17 的 A 也遇到过 `for/if` 前端故障（用汇合 Assert 绕开，`QCP-JOIN-FINDING.md`）。 | 先用小单元（保留三级 k 循环 + 余数 `if` 的最小外壳）900 s 内摸清；崩溃时先试"汇合 Assert"（不改 C），再走"人工审核兼容改写"流程（补丁 + 等价说明，交监督者预审、用户签字，签字前不算完成）。 |
| R2 | **源整核规模**：约 160 次 intrinsic 调用（出参形式，每次一条 VC 序列），VC 总数预计 1500–3000，goal 文件可能百 MB 级，QCP 7200 s 限额紧。 | 先小单元估算规模；分片并行（w06 的做法）；必要时报告监督者在无时限环境跑。 |
| R3 | **规则工具对本源的接受度**：`XNN_UNPREDICTABLE(n < 2)` 展开为 `__builtin_unpredictable` 或 `__builtin_expect_with_probability`（取决于预处理用的编译器），R51 只覆盖后者；源有一个带循环的 `static inline` 用户函数 `safe_load_u64` 要被 R29/用户函数规则接受；`((uint32_t*) out)[nb] = b[nb]`（指针类型转换 + 下标存储）要被接受；`_MM_SHUFFLE` 宏需要预处理后常量折叠。 | 第二阶段第一件事：对源跑工具，拒绝即写 `REQUEST-TOOL.md`（最小复现），其余部分继续。 |
| R4 | **RVV 目标的 QCP 侧**：`vuint8m1x8_t` 元组类型与 `x8` 段合同、`vssseg8e8` 的 8 份交织稀疏资源拼接（见 4.2）。 | 依赖库补资源形状与拼接引理；库未补之前只做不依赖它的部分（目标生成、差分、源侧证明）。 |
| R5 | **库缺项多**：x86 5 个 + 通用辅助 2 个、RVV 6 个、HVX 0 个（只有通用辅助）。每个要有具名 Coq 函数 + 差分测试。 | 等库维护者；`unaligned_load_u64` 是源侧阻塞项（没有它源无法进 QCP）。 |
| R6 | **HVX 次级为标量**：`k < 128` 全走标量，可能被评审认为"HVX 目标去向量化"。 | 已在 2.2 明示是取舍并给出备选；请监督者裁定。 |
| R7 | **`safe_load_u64` 的循环证明**：`value |= (uint64_t) bytes[i] << (i * 8)` 的循环不变式与 `< 2^64`、`n <= 8` 的前提（源只有 `assert(n <= sizeof(uint64_t))`，调用点 `k ∈ [1,7]` 保证）。 | 中等，已有类似"字节折叠"引理可借（`IntegerFold.v`）。 |
| R8 | **偏置头足迹**：NC 余数块只写 `n` 个字；目标的 `vl = 4n` 字节写同样足迹，但 `vsetvl_e8m2(4n)` 的 `4n ≤ 28 ≤ VLMAX(32)` 落在确定区间，三种 VLEN 都成立。 | 无风险，记录以便复核。 |

## 11. 需要监督者的事项（推荐方案先写）

1. **注册状态**（第 0 节）：推荐继续做，计数里单独标注"源未被 config 注册"，性能基线记"无同布局 scalar"。
2. **目标结构**（第 2 节）：推荐 RVV 用一个 `static XNN_INLINE` 辅助函数承载 k 方向；HVX 次级（`k < 128`）保持标量、与源同结构；两项请确认。
3. **库请求**（第 4 节）：请库维护者补 x86 5 个 + RVV 6 个 intrinsic 合同和稀疏段存储拼接引理，以及通用辅助 `unaligned_load_u64`/`unaligned_store_u64`；HVX 不缺指令。确认后我再写成 `REQUEST-INTRINSIC.md` 的正式格式。
4. 条件 `C-new-1..4` 的编号分配与 `C-new-4`（`uint32_t*` 非对齐存储）是否登记。

## 12. 修订（2026-11-14，按监督者 11-13 的审批意见）

1. **注册状态：** 批准继续。ledger 里单列"source not registered by any config (test/bench only)"，RVV、HVX 各算一次迁移；最近的真实回退写 `x4__scalar_u2`（`gemm-config.c:2135-2140`，kr=1），并注明布局不同（kr=1 vs kr=8）。
2. **RVV 辅助函数：** 批准。登记为 V 类结构差异（`[VEKTO-V-candidate]`）：论据是主块与余数块的 k 方向代码在源里逐字重复，辅助函数只是把同一段代码提出来，调用点之前的行指针钳位与偏置头保持原样，写入足迹与源相同，差分测试按位核对。
3. **HVX 次级级——第 2.2 节原方案作废。** 监督者的批准条件是"源在这些部分本身是标量"。**核对源后，该条件不成立：** 源的 8×8 级（`x8-packw-x8c8-gemm-goi-avx2.c:138-162` 与 `296-320`）和余数级（`164-190` 与 `322-348`）虽然取数是标量（`unaligned_load_u64` / `safe_load_u64`），但随后都用 256 位向量代码装配和存储：`_mm256_set1_epi64x`（140、144、168、172、298、302、326、330 行）、`_mm256_blend_epi32`（141-143、145-147、169-171、173-175、299-301、303-305、327-329、331-333 行）、`_mm256_storeu_si256`（每块 2 次）。按"源向量化的部分目标也要向量化"，HVX 的这两级必须向量化。
   - 已用探针 `probes/hvx_8x8_probe.c` 验证可行：镜像源结构——`set1_epi64x` ↔ `vsplat(hi32)`、`vsplat(lo32)` 经 `vshuff(Rt=4)` 取 lo；`blend` ↔ `Q6_Q_vsetq_R` + `Q6_V_vmux_QVV`；存储 ↔ 一次 `Q6_V_vstu_variable(out, 64, acc)`。qemu-hexagon 7.2 v67 与 11.1.3 v73 都 `bad=0`（`logs/hvx_8x8_probe.log`）。
   - 因此 HVX 的 8×8 与余数两级是向量的；仍保持标量的只有**取数**（`unaligned_load_u64`、`safe_load_u64`，源里同样是标量）和偏置头的逐字复制（源里是向量 `loadu/storeu`——**这一项源也是向量**：`b != NULL` 主块是 `_mm256_loadu_si256/storeu`（第 76-78 行；`b == NULL` 的零头在第 80 行），余数块是 `((uint32_t*) out)[nb] = b[nb]` 的标量循环（第 233-235 行；`b == NULL` 零头在第 238 行））。所以主块的偏置头也要向量化：HVX 用 `Q6_V_vstu_variable(out, 32, 向量)`，向量由 `bias` 的 32 字节装配——**需要一个 8 字的越界安全载入**，同样用 8 次 `vsplat` + `vsetq`/`vmux` 的字级装配（与 8×8 级同法，已有探针覆盖同一机制）；余数块的偏置头源本身是标量字循环，目标保持标量字复制（`unaligned_store_u32`，已有）；`b == NULL`：`Q6_V_vstu_variable(out, 32, vsplat(0))`。
4. **库请求：** 已写成 `REQUEST-INTRINSIC.md`。相对第 4 节的变化：HVX 增加 `HVX_VectorPred` 类型、`Q6_Q_vsetq_R`、`Q6_V_vmux_QVV`；`unaligned_store_u64` 降为可选。
5. **预算：** 单次超过 7200 s 的整核运行写进 REPORT 交监督者。
