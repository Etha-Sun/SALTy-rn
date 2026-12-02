# W36 / E2-15：x8 / x16 / x24 / x64-transposec（x86 → RVV + HVX）第一阶段 PLAN

2026-11-13。第一阶段只写计划：没有生成目标代码，没有写 spec，没有开始证明，没有改仓库任何文件。`work/scratch/` 里只有两个侦察性小程序（见第 9 节），不是交付物。
已读：E2-COMMON、ADDENDUM（11-13）、STARTER-KIT、三份 SUPERVISOR-NOTICE（C-018、X-C、NaN）、CONDITIONS、PROOF-GUIDE 相关段、规则工具 README（R17/R39/R45/R47）、intrinsics-v1.6.6（`rvv/rvv_ops.json`、`x86/ops.json`、`hvx/HVX-REPORT.md`、`common/common_contracts.h`）、w26-e3-transposec 与 c11-x32-transposec 的 REPORT/PLAN、w06 的报告和 HVX 目标。

## 0. 结论（要监督者裁定的事放在最前）

**先决定做哪几个宽度、为什么：**

| 宽度 | RVV | HVX | 理由 |
|---|---|---|---|
| x16 | 做（第一个，试点） | 做（第二批，视 x64 HVX 的实测规模） | 源最小（275 行）、结构与 w26 的 x32 SSE 几乎相同，能最大限度复用 XtLib；RVV 目标是 `vlsseg*e16`，目前统一库里完全没有 e16 的跨步操作 |
| x64 | 做 | 做（HVX 里最简单：16×16 个 u64，vshuff 四级） | 源最小（139 / 99 行）；**但 x64 的 const kernel 在本 pin 里不会被 transpose 算子选中**（第 1.3 节），价值要如实写 |
| x24 | 做 | **待探路**（3 字节不是 2 的幂，vshuff 不能直接用；先在 QEMU 上探 `vdelta/vrdelta`，不可执行就只做 RVV） | RVV 目标最简单：`vlsseg3e8` + `vsseg3e8` 一对指令；源 193 行 |
| x8 | 做 | 暂不做（128×128 字节的 tile：每个 tile 128 次载入、7 级 × 64 对 vshuff、128 次存储，规模约为 x32 HVX 的 5 倍，证明预算上不划算） | 源 747 行（SSE2 mov），是四个里最大的 |

**要监督者裁定的设计问题（每条附推荐）：**

1. **x8 / x16 的 x86 源用哪一档？** config 的最高档是 AVX2（`transpose-config.c:129-130`：x8 `32x32_reuse_switch_avx2` 1567 行，x16 `16x16_reuse_switch_avx2` 713 行），同一 config 里 SSE2 档也登记着（`:111-112`：x8 `16x16_reuse_mov_sse2` 747 行，x16 `8x8_reuse_multi_sse2` 275 行；BRIEF 给的例子正是后者）。**推荐：第一阶段以 SSE2 档为源**（同一个 config 登记的基线 x86-64 实现，规模小 2–5 倍），AVX2 档作为可选扩展，在报告里写明这是对"最高档"的偏离及原因；x24（SSSE3）和 x64（AVX 4x4，`:124`，最高档本身就小）不受影响。若监督者坚持 AVX2，x8 的工作量要乘 2–3，且 `switch` 加 `XNN_FALLTHROUGH` 的工具支持需要先确认（AVX2 x8 有 186 处 FALLTHROUGH）。
2. **RVV 目标的算法取舍。** x86 源的块内转置是 unpack/shuffle 网络，RVV 没有对应的指令序列；XNNPACK 自己的 RVV x32 kernel（`src/x32-transposec/rvv.c.in`）的做法是：用跨步段载入 `vlsseg<NF>e<SEW>` 一次取 NF 列（载入本身完成转置），`vget` 拆出各列，`vse` 顺序写出，宽度尾部用 `switch(block_width)` 取 NF=7..2 与 NF=1（`vlse`）。**推荐：目标沿用这套算法并推广到 SEW=8/16/64**（x24 用 `vlsseg3e8/vsseg3e8`），与 XNNPACK 自有 RVV 实现同源，不是为了好证而另造。两处与 `rvv.c.in` 不同，需要监督者认可：(a) `rvv.c.in` 把 tile_height 固定为 VLEN/32（四个 VLEN 四份文件），目标要求 VLEN 无关，所以改成按 `vl = vsetvl(bh)` 分段推进，没有 `bh & k` 的尾部阶梯；(b) 每列组的列数 NF_max 取值：`rvv.c.in` 是 8，推荐取 4（switch 只有 NF=1..4 四个分支；c11 的 RVV x32 整核 QCP 生成就超过 2 小时，分支越多越慢）；NF_max 是目标自己的设计常量，不是源的常数，不影响语义。LMUL=1（与 `rvv.c.in` 一致；`NF*LMUL ≤ 8`）。
3. **HVX 尾部怎么做。** XNNPACK 的 `hvx.c.in` 对高度尾部用标量循环（"This tail code is for the case where TILE_SIZE==32"）。ADDENDUM 第 1 条禁止"改成标量"。**推荐：HVX 目标的尾部沿用 x86 源的做法**（行指针别名到最后一个有效行 + 按有效字节数的部分存储，库里已有 `Q6_V_vstu_variable`），不用标量循环；列方向的宽度尾部用 `switch(rem)` 的 SWITCH 变体（`hvx.c.in` 的 OUT_PTRS=SWITCH 分支）。
4. **QCP do-while 崩溃补丁。** w26 的两个 SSE/NEON 单元都在 "外层 do-while + 内层 `for(;bh>=N;bh-=N)` + 之后紧跟 `if (bh != 0)`" 处段错误（rc=139），靠用户签字的 `bh = bh;` 补丁解决，签字只覆盖当时的两个补丁（`SUPERVISOR-NOTICE-patch-signed.md`）。四个 x86 源都是同一形状（x8 mov / x64 SSE2 mov 在 for 与 if 之间多一句 `o = o + tile_hbytes;`，是否崩溃要实测），**预计会需要 4 个新补丁**。**推荐**：第二阶段第一天就用 w26 的 `mkpatch.py` 从工具输出生成全部补丁，连同等价说明和 QEMU 差分一起批量提交，请监督者一次问用户是否对"同一形状的 `bh = bh;` 补丁"作类别性批准（不然每个补丁等一次签字）。RVV 目标是新代码，用 `while (bh != 0)` 单循环分段推进，没有 "for 之后 if" 的形状，预计不需要补丁。
5. **x24 的 HVX 与 x8 的 HVX**：见 0 节表。需要监督者同意的是"HVX 不覆盖全部四个宽度"这个范围，以及 x24 的探路规则（QEMU v67 上 `vdelta/vrdelta` 不可执行、或差分不通，则该宽度只做 RVV，并把原因写进报告）。
6. **x32 不做。** XNNPACK 在 RVV（`transpose-config.c:157-171`，`xnn_x32_transposec_ukernel__{4x4,8x8,16x8,32x8}_rvv`）和 HVX（`:188`，`32x32_multi_multi_hvx`）上已有 x32 原生 kernel，不满足 E2 前提；x32 的 NEON↔SSE 属 E3-35（w26），RVV 8xv2 属 E1（c11）。

## 1. 源 kernel 与 config 注册位置

### 1.1 x86 源（`benchmark/XNNPACK` @ `867d5a3447`；全部逐字节进 `impl/`）

| 宽度 | 档位 | kernel | 文件 | config 行 | 行数 | sha256 前 16 位 |
|---|---|---|---|---|---|---|
| x8 | SSE2（推荐） | `xnn_x8_transposec_ukernel__16x16_reuse_mov_sse2` | `src/x8-transposec/gen/x8-transposec-16x16-reuse-mov-sse2.c` | `:111` | 747 | `9e4f64f15c242c06` |
| x8 | AVX2（config 最高档，可选） | `…__32x32_reuse_switch_avx2` | `…/x8-transposec-32x32-reuse-switch-avx2.c` | `:129` | 1567 | `5a48829e59d1f3d7` |
| x16 | SSE2（推荐） | `xnn_x16_transposec_ukernel__8x8_reuse_multi_sse2` | `src/x16-transposec/gen/x16-transposec-8x8-reuse-multi-sse2.c` | `:112` | 275 | `3c0f156cbc64b075` |
| x16 | AVX2（可选） | `…__16x16_reuse_switch_avx2` | `…/x16-transposec-16x16-reuse-switch-avx2.c` | `:130` | 713 | `b16201d08061b8fa` |
| x24 | SSSE3（唯一档） | `xnn_x24_transposec_ukernel__4x4_ssse3` | `src/x24-transposec/x24-transposec-4x4-ssse3.c`（非 gen） | `:118` | 193 | `675fb1e67eb0bf07` |
| x64 | AVX（config 最高档，推荐） | `xnn_x64_transposec_ukernel__4x4_reuse_multi_avx` | `src/x64-transposec/gen/x64-transposec-4x4-reuse-multi-avx.c` | `:124` | 139 | `edd9d5b1908b8511` |
| x64 | SSE2（备选） | `…__2x2_multi_mov_sse2` | `…/x64-transposec-2x2-multi-mov-sse2.c` | `:113` | 99 | `431ad4e0808b964b` |

config 里每个宽度先设标量默认，再按 `hardware_config->arch_flags` 逐档覆盖（`:101-132`），所以"实际注册"取决于硬件档。完整 sha256 在第二阶段进 `ledger.json`。

### 1.2 RVV / HVX 回退到 scalar（性能基线记录）

| 宽度 | RVV 回退（`:147-176`） | HVX 回退（`:177-197`） |
|---|---|---|
| x8 | `xnn_x8_transposec_ukernel__2x4_scalar_int`（`:151`） | 同（`:181`） |
| x16 | `xnn_x16_transposec_ukernel__2x4_scalar_int`（`:153`） | 同（`:183`） |
| x24 | `xnn_x24_transposec_ukernel__1x2_scalar`（`:155`） | 同（`:185`） |
| x64 | `xnn_x64_transposec_ukernel__4x2_scalar_int`（`:173`） | 同（`:194`） |

均确认是 scalar。性能基线就是这些 kernel（本轮不测）。

### 1.3 两个侦察发现（影响价值判断和条件）

- **x64 的 const kernel 在本 pin 里不会被 transpose 算子选中。** `src/operators/transpose-nd.c:296-333`：`switch (ukernel_selector)` 只有 `case 1/2/3/4`（x8/x16/x24/x32）；元素大小 8 落入 `default`，选 `transpose_config->xx.variable_size_ukernel`（`xnn_xx_transposev_ukernel__1x1_scalar_memcpy`）。全仓库对 `x64.const_size_ukernel` 没有使用者，`transpose-config.c` 之外只有测试和 `bench/xN-transposec.cc` 引用 x64 kernel。结论：x64 在 config 里确实回退 scalar，也确实有成熟 x86 实现，但 **XNNPACK 的算子路径用不到它**；仍可做（E2 的定义只看 config），但报告里要写明，且 C-022 的"调用方依据"对 x64 不成立（见第 6 节）。
- **x24 的 assert 比其余三个更严：** `x24-transposec-4x4-ssse3.c:31-35` 是无条件的 `assert(output_stride >= block_height*3); assert(input_stride >= block_width*3);`（还重复写了两遍），而 x8/x16/x64 是 `block_width == 1 || output_stride >= …` 与 `block_height == 1 || input_stride >= …`。输入域要按各自的 assert 写，不能直接照搬 w26 的 `xt_strideok`。

## 2. 目标思路（算法如何沿用源）

块几何对四个宽度完全相同：`out[j][i] = in[i][j]`（元素 E 字节，`j < block_width`，`i < block_height`；输出字节偏移 `j*os + E*i`，输入 `i*is + E*j`）；`block_width` 方向按 tile 分组的 do-while（`doz`），宽度尾部靠"输出指针别名到 o0 + 逆序存储"或"rem = min(bw-1, tile-1) 的 mov/switch"保证只写有效列。观察关系沿用 w26 的 `xt_related`：两个缓冲区等长，且在每个被写字节（`j < bw` 且 `r / E < bh`）上相等；行填充字节两个 kernel 都不碰，不参与比较。

**RVV 目标（四个宽度同一骨架，参数 (SEW, 列组宽 NF_max)）：**
```
do {
  nf = min(bw, NF_max)
  bh' = block_height; o_k 指向本列组的输出行 k
  while (bh' != 0) {
    vl = vsetvl_e<SEW>m1(bh')
    switch (nf) { case NF: tuple = vlsseg<NF>e<SEW>(i, input_stride, vl); for k<NF: vse<SEW>(o_k, vget(tuple,k), vl) ... case 1: vlse + vse }
    i += vl*input_stride;  o_k += vl*E;  bh' -= vl
  }
  i, o_* 复位到下一列组;  block_width = doz(block_width, NF_max)
} while (block_width != 0)
```
- 沿用的东西：块几何、`doz` 列组循环、`input_reset/output_reset` 的指针复位公式（同源 `rvv.c.in` 与 x86 源）、宽度尾部按有效列数精确读写（与 XNNPACK RVV x32 同）。不沿用的东西：x86 的 unpack/shuffle 网络（无 RVV 对应物，也不需要：跨步段载入就是转置）；固定 tile_height（VLEN 无关的要求）。
- x24：`vlsseg3e8` 取一列的三个字节平面，`vsseg3e8` 以字节交错写出，一列一次（NF=1 列），不需要 `vget`/`vcreate`。
- x64：`vlse64`/`vlsseg<NF>e64`/`vse64`，SEW=64、LMUL=1。
- 读窗口：RVV 目标精确读 `(bh-1)*is + bw*E` 字节，包含在 x86 源的 OOB 读窗口之内，所以输入域取源的窗口（第 6 节）。
- 三个 VLEN（128/256/512）都要检查；vsetvl 用 RVV 1.0 非确定三段模型。

**HVX 目标（x64 为主，x16 次之；跟 `hvx.c.in` 的 REUSE/MULTI 变体同源）：** 整向量路径：载入 `128/E` 行（x64：16 行），`Q6_W_vshuff_VVR` 级联（`rt = -E`，逐级 `rt <<= 1`，级数 `log2(128/E)`；x64 4 级 × 8 对，x16 6 级 × 32 对），`lo_W/hi_W` 拆出各列，存储。高度尾部用行指针别名 + `vstu` 精确字节数（见 0 节第 3 条）；宽度尾部 SWITCH 变体。`hvx.c.in` 的 `SIZE ∈ [8,16,32]` 断言说明作者设想过 x8/x16，但模板里级数是 `log2(TILE_HEIGHT)`、载入数是 `1024/SIZE`，只有 SIZE=32、TILE_HEIGHT=32 时两者一致，所以 x8/x16 没有现成可用的 HVX 设计，要自己推广（我的读法，第二阶段动手时再核）。

## 3. HVX 是否可行及依据

- **可执行性：** 整数、字节搬运类指令都能在 QEMU 7.2 `-cpu v67` 上执行；统一库 `hvx/` 已对 `vshuffW`（Rt = 0…127 全部、−1、−2、−64、−128 等，261 例）、`lo_W/hi_W`、`vror`、`vstu`、对齐/非对齐载入存储做了 7556 例差分，5 个硬件配置全部一致（`HVX-REPORT.md` 第 3 节）。x64 要用的 `rt = -8`（x16 `-2`，x64 `-8`，之后逐级左移）按模型是 `Rt & 127` 的位集合，落在已测的 0…127 范围内，不需要新指令。
- **已有 HVX 参考：** w06 的 x8-lut（HVX 目标 + 147 VC + 差分），说明 HVX 单元走 QCP 是通的；`vshuff` 模型有具名 Coq 函数和 `Zlength` 引理。
- **规模：** x64 16×16：16 载 + 32 对 vshuff + 16 存；x16 64×64：64 载 + 192 对 + 64 存；x8 128×128：128 载 + 448 对 + 128 存。x32 的 `32x32_multi_multi_hvx` 是 32 载 + 80 对 + 32 存，作为单位。**x8 不做**的依据就是这个比值；x16 是否做取决于 x64 HVX 的实测 QCP/Coq 时间（决策规则：x64 HVX 整核证明用时 × 6 超出预算就停在 x64）。这些比例是按语句数的外推，不是测量值。
- **x24：** 3 字节元素与 128 字节向量不对齐，`vshuff`（2 的幂粒度）不适用。候选是 `vdelta/vrdelta`（任意字节置换网络）或 `valign` 组合，库里都没有，QEMU 能否执行也未验证。**探路规则：** 第二阶段先用小例子在 QEMU v67/v73 上试，能执行且结果与逐字节模型一致才继续，否则 x24 只做 RVV。
- **HVX 浮点** 与本算子无关（纯整数搬运）。环境前提：`__HVX_ARCH__ = 66`（`-mcpu=hexagonv67+hvxv66+hvx_length128b`）、`__HVX_LENGTH__ = 128`，与 w06 一致。

## 4. 需要的 intrinsic 清单（统一库 v1.6.6 缺项；第二阶段第一天写成 `REQUEST-INTRINSIC.md`，这里一次列全）

**x86（SSE2/SSSE3/AVX 源）。** 库里已有（可复用）：`_mm_loadu_si128`、`_mm_load_si128`、`_mm_storeu_si128`、`_mm_storel_epi64`、`_mm_cvtsi128_si32`、`_mm_srli_epi64`、`_mm_srli_epi32`、`_mm_unpackhi_epi64`、`_mm_shuffle_epi8`、`_mm256_loadu_si256`，以及通用库的 `unaligned_store_u16/u32`（`common/common_contracts.h`，有 C 函数体，需按门禁第 6 条执行原函数体）。缺项：

| 源 | 缺的 intrinsic |
|---|---|
| x16 SSE2 | `_mm_unpacklo_epi16`、`_mm_unpackhi_epi16`、`_mm_unpacklo_epi32`、`_mm_unpackhi_epi32`、`_mm_unpacklo_epi64`、`_mm_undefined_si128`（库里只有 `_mm_undefined_ps`） |
| x8 SSE2（在 x16 的基础上） | `_mm_unpacklo_epi8`、`_mm_unpackhi_epi8` |
| x24 SSSE3 | `_mm_unpacklo_epi8`、`_mm_unpackhi_epi8`（同上）、`_mm_or_si128`、`_mm_extract_epi16`、`_mm_bsrli_si128`（`_mm_load_si128` 对静态对齐表，R17 去掉 static 后是局部数组） |
| x64 AVX | `_mm256_maskload_pd`（库里只有 `_ps`）、`_mm256_unpacklo_pd`、`_mm256_unpackhi_pd`、`_mm256_insertf128_pd`、`_mm256_castpd256_pd128`、`_mm256_permute2f128_pd`、`_mm256_storeu_pd`、`_mm_storeu_pd`、`_mm256_extractf128_pd`、`_mm_storel_pd`、`_mm256_undefined_pd`；另 `static const int64_t mask_table[7]` + `(uintptr_t)&mask_table[rem ^ 3]` 的掩码表地址（PROOF-GUIDE 第 46、94 行记录了处理办法，W06/W15 的 `MaskAddr.v` 可参考；是否被 R17/R45 覆盖要二阶段实测） |
| x64 SSE2（备选） | 无新增（`_mm_unpacklo_epi64`、`_mm_undefined_si128` 与 x16 重合） |

去重后 x86 新增合计 22 个：SSE 族 11 个（x16 的 6 个 + x8 多出的 2 个 `unpack{lo,hi}_epi8`〔x24 共用〕+ x24 多出的 3 个 `or_si128`、`extract_epi16`、`bsrli_si128`），x64 AVX 11 个。我会在 REQUEST 里按 intrinsic 逐个列"用到的位置、建议语义、X-C 形式"。

**RVV。** 库里 RVV 的跨步/段操作只有 `u32m2`（`vlse32_v_u32m2`、`vlsseg{2,3,4}e32_v_u32m2x{2,3,4}`、`vsse32`、`vsseg2e32`，各有 `_ustride`），载入/存储也基本是 e32/e8 的 m2/m8。本算子全部缺。按**家族**请求（SEW ∈ {8,16,64}，LMUL=1，三个 VLEN）：
- `vsetvl_e8m1`（已有）、`vsetvl_e16m1`、`vsetvl_e64m1`；
- 跨步载入 `vlse{8,16,64}_v_u{8,16,64}m1`；跨步段载入 `vlsseg{2,3,4}e{8,16,64}_v_u{…}m1x{2,3,4}`（NF_max = 4 的推荐值；若取 8 则为 2..8）；以上都要 `size_t` 步长的 `_ustride` 版本（c11 的 QCP-017/018 教训：signed64 provider 在 size_t 步长上有前端问题，见 `rvv/README-ustride.md`）；
- `vget_v_u{8,16,64}m1x{2,3,4}_u{…}m1`（2+3+4 = 9 个/宽度）；
- 顺序存储 `vse{8,16,64}_v_u{8,16,64}m1`；
- x24：`vlsseg3e8_v_u8m1x3`（`_ustride`）与 `vsseg3e8_v_u8m1x3`（含类型 `vuint8m1x3_t` 的拷贝 provider）。
我已确认 clang 20.1.2（zig）能编译这些 intrinsic（`__riscv_vlsseg3e8_v_u8m1x3`、`vsseg3e8`、`vlsseg8e16`、`vlsseg8e64`、`vget`、`vse16/64`），**QEMU 上的执行没有试成**：本会话里运行 QEMU 需要审批，被拒。执行级验证留到第二阶段（以及合同库的差分）。数量：NF_max=4 时每个宽度约 14 个，x8/x16/x64 共约 42 个，x24 约 2–3 个；这些是同一生成器 `gen_rvv.py` 的家族扩展，不是 40 个手写合同。

**HVX。** 已有：`Q6_W_vshuff_VVR`、`Q6_V_lo_W`、`Q6_V_hi_W`、`Q6_V_vstu_variable`、`Q6_V_vror_VR`、`HVX_UVector` 载入/存储（只有 `uint8_t / float / int` 元素类型三种）。缺项：
- `HVX_UVector` 载入/存储的 `uint16_t`、`uint64_t` 元素类型版本（x16、x64 源/目标的指针类型是 `uint16_t*`/`uint64_t*`；如果规则工具/库允许用 `uint8_t` 视图则不需要，要监督者或库维护者定）；
- `HVX_VectorPair` 的拷贝（已有 `copy_HVX_VectorPair`）；
- x24（探路后才能定）：`Q6_V_vdelta_VV`、`Q6_V_vrdelta_VV`，也可能 `Q6_V_valign_VVR`；
- 标量辅助（无 intrinsic）。
HVX 部分缺项目前只有这些，x24 的清单要等探路结果；我会在探路后补一次，不会分批零散提。

## 5. 可复用的旧包与复用比例

| 旧包 | 复用什么 | 预计复用程度 |
|---|---|---|
| **w26-e3-transposec**（x32，NEON tbl128 ↔ SSE 4x4，已批准） | 十个门禁的 `check.py` 与 `proof/lib/*`（B1 扫描、witness 抽取、call closure、difftest 重跑）整体；`XtLib` 22 个文件（2070 行）里与 ISA 无关的部分——字节内存模型 `XtBase`、几何 `XtGeom`、`XtMem`、`XtLane`、`XtBits`、自动化 `XtAuto`、`XtHelpers`、`XtResult`；`Observation.v`；`gen_*.py` 的分片/块生成器；`mkpatch.py`；C-018/C-022/C-024/C-026 条件及其写法；`xt_strideok` 绕开 QCP 纯 `||` 缺陷的做法 | 门禁与生成脚本**基本全复用**；Coq 几何库需要把写死的 `4`/`16*ceil(bw/4)`（`xt_nin` 等）推广成元素大小 E 和 tile 宽，**预计改动 20–30%**；`XtSse*` 的向量模型要按 unpack 系重写（x16 与 x32 SSE 的 `_MM_TRANSPOSE4_PS` 不同） |
| **c11-x32-transposec**（E1，RVV 8xv2；未完成） | RVV 跨步载入的 `_ustride` 库规格与 QCP-017/018 教训、`RvvDomain.v`/`ObjectWindow.v`（C-031/C-024 的有效 stride 引理）、signed-stride 的 Coq 事实、"三个 VLEN 共享池"的 `run_rvv.py` 结构 | 引理和运行结构复用；**但 c11 的 RVV 整核 QCP 生成本身没有跑完（>2 小时需监督者长运行）**，所以 RVV 单元的 QCP 规模是未知数，这是最大的不确定性 |
| **w06-e2-x8lut** | 三整核（源 + RVV×3 + HVX）的 `check.py` 结构、RVV 三 VLEN 差分、HVX 差分与负对照、`vtail` 对齐前提的记法、AVX 掩码表 `MaskAddr.v` | 包结构与差分框架复用；内核证明不复用 |
| w10 / w09 / w08 | X-C 出参形式的 x86 单元写法、`MaskAddr`、分片生成 | 按需查阅 |
| 旧 `x32-transposec` QCP 包（`build/qcp-kernel-framework/verification/qcp/verified/x32-transposec/`） | `Geometry`、`SignedStrideFacts` 的点态转置几何 | 只作思路参考，不继承证明信用 |

**与 E3-35（w26）的关系：** 同一个算子族、同一接口（`input, output, input_stride, output_stride, block_width, block_height`）、同一几何和同一观察关系；W36 是把 w26 的几何推广到 E ∈ {1, 2, 3, 8}，并把 NEON 一侧换成 RVV/HVX 目标。w26 的 SSE 单元（`x32-transposec-4x4-sse.c`，120 行）与 x16 SSE2 8x8（275 行）是同一类结构（4 或 8 个输出指针别名到 o0，高度尾部 `i_k = i_{k-1}` 别名，`bh & 4/2/1` 阶梯存储），所以 x16 是推广 XtLib 的试点宽度。

## 6. 预计登记的条件（二阶段 spec.c 里用 `[VEKTO-…]`，英文 `candidate`）

| 编号 | 内容 | 来源类别 | 备注 |
|---|---|---|---|
| C-018（沿用） | 输入与输出缓冲区不重叠；不覆盖原地调用 | 我们自己的选择（建模限制） | 输出类型相同，适用；无 `restrict` |
| C-022（沿用，写成 E 无关） | `block_width >= 1 且 block_height >= 1` | XNNPACK 运行时强制（调用方 `transpose-nd.c` 的 tile 来自 pthreadpool 的 `min(tile, range-start) ≥ 1`） | **x64 的调用方依据不成立**（算子不选 x64 kernel），只有测试/bench 调用；报告里单列，仍按 w26 先例采用，等监督者裁定 |
| C-024（沿用） | `PI + nin <= UINT64_MAX`、`PO + nout <= UINT64_MAX` | C 未定义行为（C11 6.5.6p8） | 已被接受 |
| C-026 推广（`XNN_OOB_READS` 窗口） | 输入可读 `(bh-1)*is + W_s`，其中 `W_s` 是源的整行读：x16 SSE2 `16*ceil(bw/8)`；x8 SSE2 `16*ceil(bw/16)`；x24 `12*floor((bw-1)/4)+16`；x64 AVX 用 maskload 精确读，**不需要** | XNNPACK 运行时强制（`XNN_EXTRA_BYTES` = 16 字节，`include/xnnpack.h:28-32`；测试里的输入缓冲用 `XnnExtraBytes` 分配，`test/xN-transpose.cc`） | w26 的 C-026 编号沿用，参数化 |
| C-0xx（候选，需编号） | x16/x64 的 `input`/`output` 指针按元素大小对齐、`input_stride`/`output_stride` 是元素大小的倍数 | C 未定义行为（`const uint16_t*`/`uint64_t*` 对象指针的对齐，C11 6.3.2.3p7）；算子路径下由 `transpose-nd.c` 的元素步长保证 | RVV `vlse16/64`、`vlsseg*e16/64` 在非对齐步长上，硬件可能陷入；c11 的 `DOMAIN.zh-CN.md` 已有同类条件，二阶段对照其措辞 |
| C-031（沿用于 RVV 目标） | 输入窗口和输出窗口各在同一个 C 对象内（或尾后一位），指针加法有定义 | C 未定义行为（C11 6.5.6p8） | c11 已被监督者接受 |
| XNNPACK assert 域 | x8/x16/x64：`bw == 1 \|\| os >= bh*E` 与 `bh == 1 \|\| is >= bw*E`；**x24：无条件 `os >= 3*bh` 且 `is >= 3*bw`** | 只有 assert（`NDEBUG` 下不检查）+ 调用方构造保证 | 写成不透明谓词 `xt_strideok`（避开 QCP 被调函数 Require 中纯 `\|\|` 只证第一个析取支的缺陷），入口 Assert 重述原式 |
| R47（建模假设，沿用） | `_mm_undefined_si128()` / 未初始化向量的读取建模为任意值 | 建模选择 | x16 的 `v3_7`、x64 AVX 的 `v2_3`、x64 SSE2 的 `v1_1` 都在高度尾部被读取；不影响被写字节；库里要补 `_mm_undefined_si128`/`_mm256_undefined_pd` |
| 零尺寸（沿用 w26 的 D 段） | `block_width = 0` 或 `block_height = 0` 时源的行为 | — | 被 C-022 排除；保留"原版在该输入上的行为"的记录 |

没有计划登记 NaN 类条件（纯整数搬运）。没有计划缩小输入域或放宽观察关系。

## 7. 工作量估计与阶段安排

数据点：w26（x32 SSE 4x4 ↔ NEON 4x4）从开始到整包 `check.py` rc=0 用了 7 轮，中途遇到工具缺口（G-T4/R38/R47）、QCP 段错误补丁、OOM（单条 VC 超过 32 GiB）；终盘 76 分钟、769 条义务、107 个 coqc。w06（AVX2 lut + RVV×3 + HVX）QCP 整核 2095 s、Coq 约 1000 s/分片。c11 的 RVV 整核 QCP 超过 2 小时。以下为外推，**不是测量**；按语句数把 w26 SSE 的 330 条 VC 缩放（x16 ≈ 2–3×、x24 ≈ 1.5×、x64 AVX ≈ 1×、x8 SSE2 ≈ 6×，RVV 每个 VLEN 另算）：

| 阶段 | 内容 | 相对规模 | 说明 |
|---|---|---|---|
| M0（第一天，批量） | `REQUEST-INTRINSIC.md`（x86 + RVV 家族 + HVX）、`REQUEST-TOOL.md`（若有）；生成全部 `bh = bh;` 补丁及等价说明；x86 源在本机与 scalar 的差分（已做侦察，见第 9 节）；RVV/HVX 目标定稿前的 QEMU 探路（含 x24 `vdelta` 探路） | 小 | 缺合同的部分在这之后会停下等库，不自己写合同 |
| M1 | **x16**：SSE2 源 + RVV×3；XtLib 推广到 E；`equivalent` 三整核流程打通到 `check.py` rc=0 | 中（与 w26 同级，但门禁和几何库复用） | 试点；之后的宽度主要是参数替换 |
| M2 | **x64**：AVX 源 + RVV×3（+ HVX 16×16） | 小到中 | HVX 的第一个试点，决定 x16 HVX 做不做 |
| M3 | **x24**：SSSE3 源 + RVV×3；HVX 视探路 | 中 | 3 字节几何、六张 `pshufb` 表、unconditional assert |
| M4 | **x8**：SSE2 源 + RVV×3 | 大（源 747 行，约 2000 条 VC 的量级） | 规模最大，放最后；若 QCP 单次超过 2 小时，命令写进 REPORT 交监督者 |
| M5 | x16 HVX（视 M2 实测） | 大 | x8 HVX 不做；x24 HVX 视探路 |
| 可选 | AVX2 档（x8/x16）作为第二个源 | 大 | 需要监督者决定，且 `XNN_FALLTHROUGH` 的 switch 支持要先确认 |

迁移计数（ADDENDUM 第 8 条）：一个算子迁到 RVV 和 HVX 算两次迁移。按推荐范围：RVV × 4（x8/x16/x24/x64）+ HVX × 1–3（x64、x16，x24 视探路），算子族内变体（SSE2/AVX2 档、mov/switch/multi）逐个列出，不单独计数。

**每个包的门禁（沿用 w26/w06 的十个门禁加 E2 的目标冻结）：** identity（源 sha256、工具 sha256、库 sha256）、lowering（工具重新生成逐字节相同）、units、qcp、coq、final_check、Print Assumptions（白名单，且不得出现 `addr_of_arrow_field_inv`）、witness、call_closure、difftest（每次重跑：合同库对 gcc/QEMU 真指令，内核级对 scalar 与 x86 源）、"原版不等价"结果（若有）、B1 扫描、合同逐字相等（含函数名和签名）、`status.json` 记完整命令行、无 `--update*`。

## 8. 风险

1. **RVV 整核 QCP 的规模和时间未知**（c11 的同类 RVV x32 生成超 2 小时）。缓解：单循环分段推进（没有 "for 之后 if" 形状、没有尾部复制）、NF_max 取 4、先做小单元（NF=1 一个 case）摸规模，再上整核；整核 `timeout ≤ 7200`，超出写进 REPORT 交监督者。
2. **do-while 崩溃补丁需要用户签字**，每个 x86 源一个（第 0 节第 4 条）；签字前该包不能算完成。缓解：批量提交、请求类别性批准。
3. **库缺项很多**（x86 约 20 个、RVV 约 45 个家族成员、HVX 若干）。W36 不能写合同；M0 之后要等库。缓解：REQUEST 一次列全；等待期里做不依赖合同的部分（XtLib 推广、几何证明、差分框架、目标定稿和 scalar 差分）。
4. **x64 不被算子选用**（第 1.3 节）：可能被评审认为 x64 价值低。缓解：如实写入；x64 成本也最低。
5. **x24 HVX 可能做不了**；x8 HVX 不做；所以"四宽度 × (RVV + HVX)"的完整矩阵不会满。如实报告，不用"部分完成"冒充完整。
6. **QCP 对 `static const` 对齐表、`mask_table` 地址运算、`_mm_undefined_*`** 的处理要实测（R17/R45/R47 覆盖范围；PROOF-GUIDE 记录过 `(uintptr_t)&mask_table[7] - batch` 在 W05 失败）。
7. **过程：** 一个 run-dir 只能有一个 `check.py`（w26 的教训）；单个 coqc ≤ 32 GiB、`--jobs 32`，不降并发；w26 曾有单条 VC 超过 32 GiB，XtLib 里的 `lia`/`vc_euclid` 战术要沿用已修好的版本（`vc_notin` 版）。

## 9. 本轮做的侦察（不是交付物，`work/scratch/`）

- `scratch/dt/`：x86 本机差分，对 scalar 的转置定义逐元素比较，并检查输出窗口前后各 128 字节哨兵与行填充字节不被改写；`bw, bh ∈ [1,70]`、4×4 种 stride 余量，加 7 个大尺寸；断言开（`-O1`，未定义 `NDEBUG`）。**7 个候选源全部 0 失败：**

  | kernel | 用例数 | 失败 |
  |---|---|---|
  | x8 `16x16_reuse_mov_sse2` | 79667 | 0 |
  | x8 `32x32_reuse_switch_avx2` | 79667 | 0 |
  | x16 `8x8_reuse_multi_sse2` | 79667 | 0 |
  | x16 `16x16_reuse_switch_avx2` | 79667 | 0 |
  | x24 `4x4_ssse3`（`is >= 3*bw`、`os >= 3*bh` 全程成立） | 78731 | 0 |
  | x64 `4x4_reuse_multi_avx` | 79667 | 0 |
  | x64 `2x2_multi_mov_sse2` | 79667 | 0 |

  这只说明域内（`bw, bh ≥ 1`、满足各自 assert）源 kernel 没有在本机上暴露出与 scalar 的差异，不是证明，也不涉及 RVV/HVX。第一次跑 x24 时我的 harness 在 `block_height == 1` 用了任意 `input_stride`，被 x24 的无条件 assert 打断（rc=134），这就是第 1.3 节"x24 assert 更严"的发现来源；已修 harness（`ESZ == 3` 分支）。
- `scratch/probe/rvvprobe.c`：确认 clang 20.1.2（zig）能编译 `vlsseg3e8/vsseg3e8/vlsseg8e16/vlsseg8e64/vget/vse16/vse64`（编译通过）；QEMU 执行被会话权限拒绝，未取得运行结果。

## 10. 第二阶段启动前请监督者确认

1. 第 0 节 1–5 条（尤其：x8/x16 用 SSE2 档作源；RVV 目标的算法取舍和 NF_max；HVX 尾部做法；补丁类别性批准；HVX 范围与 x24 探路规则）。
2. x64 要不要做，鉴于算子不选用它（推荐：做，成本最低；写明）。
3. QEMU 运行权限：第二阶段的差分测试每个包要运行大量 QEMU/本机二进制，本会话里运行 QEMU 需要审批；需要在启动第二阶段的会话里放行 `qemu-riscv64-static` / `qemu-hexagon-static`，否则差分和 intrinsic 合同忠实性证据无法产生。

## 附：本阶段未修改任何仓库文件；没有 git 操作；没有后台进程遗留（侦察程序均已前台跑完）。
