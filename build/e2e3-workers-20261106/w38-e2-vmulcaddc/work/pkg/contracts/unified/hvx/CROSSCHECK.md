# HVX 交叉核对（W06、W15 对统一库）

范围：`inventory.json` 里 `hvx:*` 条目出现的全部具名 Coq 函数及其闭包（W06：`hvx_loW hvx_vror hvx_vlut32 hvx_vlut32or hvx_vshuffW hvx_vloadu`，闭包 `hvx_lut32_lane hvx_vshuff hvx_vshuff_stage hvx_lo_W hvx_hi_W vgen hseq vwidth`；W15：`hvx_splat_list hvx_and_list hvx_or_list hvx_abs_list hvx_loadu_list hvx_storeu_list hvx_store_tail_list`，闭包 `M32 agen amap2 bits32 of32`）。
每一项在 `coq/CrossCheck.v` 里有一条**编译通过的引理**（`check_hvx.py` 的 g05 机械检查"清单里每个函数都有引理"，g06 对引理做 `Print Assumptions`）。两个包的原始文件逐字节拷贝在 `crosscheck/`（g01 核对与包内原件的 sha256 相同）。**没有发现任何一个包函数与库函数不一致，所以没有"反例 + 真机裁定"条目**；差异只在形状上。

## 对应表

| 包 | 包内函数 | 库函数 | 引理 | 说明 |
|---|---|---|---|---|
| W06 | `hvx_vror v rt` | `hvx_vror` | `w06_vror` | 无条件相等（W06 的 `vgen`/`hseq` 与库的 `hgen` 是同一列表，`w06_vgen_hgen`） |
| W06 | `hvx_lut32_lane` | `hvx_lut32_lane` | `w06_lut32_lane` | 逐字相同 |
| W06 | `hvx_vlut32 vu vv rt` | `hvx_vlut32` | `w06_vlut32` | 前提 `Zlength vu = 128`（W06 用 `map`，库用 128 个下标生成） |
| W06 | `hvx_vlut32or vx vu vv rt` | `hvx_vlut32or` | `w06_vlut32or` | 前提 `Zlength vx = Zlength vu = 128`（W06 用 `combine`） |
| W06 | `hvx_vshuff_stage`、`hvx_vshuff` | 同名 | `w06_vshuff_stage`、`w06_vshuff` | 无条件相等（`fold_left_ext` 归纳） |
| W06 | `hvx_vshuffW` | `hvx_vshuffW` | `w06_vshuffW` | 无条件相等 |
| W06 | `hvx_lo_W`、`hvx_hi_W`（作用于 `list*list` 对） | `hvx_loW`、`hvx_hiW`（作用于 256 字节） | `w06_lo_W`、`w06_hi_W` | **形状差异**：W06 的 `lo/hi` 取序对的分量，库按"低向量在前"的 256 字节取 `sublist`；两者在 `Zlength vu = Zlength vv = 128` 时相等 |
| W06 | `hvx_loW w`（`sublist 0 128 w`） | `hvx_loW` | `w06_loW` | 逐字相同 |
| W06 | `hvx_vloadu mem a` | `hvx_load_u8 L idx` | `w06_vloadu` | **形状差异**：W06 的合同是 `n >= 128` 且 `idx = 0`、读越界补 0；库是一般形式 `0 <= idx`、`idx + 128 <= n`。引理在 `0 <= a`、`a + 128 <= Zlength mem` 时相等；越界补 0 的分支在合同里不可达 |
| W15 | `hvx_splat_list x` | `hvx_vsplat x` | `w15_splat` | **形状差异**：W15 是 32 个 u32 lane，库是 128 字节；`hvx_words (hvx_vsplat x) = hvx_splat_list x`，涉及 `x mod 2^32`（`u32_byte_mod`） |
| W15 | `hvx_and_list`、`hvx_or_list` | `hvx_vand`、`hvx_vor` | `w15_and`、`w15_or` | `hvx_words (hvx_vand V W) = hvx_and_list (hvx_words V) (hvx_words W)`，前提 `V W` 是 128 字节的字节向量；证明用"字节映像是单射 + 按位运算逐字节"（`bytes_of_words_inj`、`bytes_of_words_land/lor`） |
| W15 | `hvx_abs_list X` | `hvx_vand V (hvx_vsplat 0x7FFFFFFF)` | `w15_abs` | W15 的 `xnn_abs_f32` 是 `vand(a, vsplat(0x7FFFFFFF))`，这是两条指令，库里没有"abs"合同，引理证明它等于这个组合 |
| W15 | `hvx_loadu_list L` | `hvx_load_f32 L idx` | `w15_loadu` | **形状差异**：W15 是 `FloatArray::full(p, 32, L)`、idx = 0；库是 `idx` 通用形式。`hvx_loadu_list (sublist idx (idx+32) L) = hvx_words (hvx_load_f32 L idx)`。`xnn_load_tail_f32` 与 `xnn_loadu_f32` 用同一个函数，引理同一条 |
| W15 | `hvx_storeu_list V` | `hvx_store_f32 V` | `w15_storeu` | `hvx_storeu_list (hvx_words V) = hvx_store_f32 V` |
| W15 | `hvx_store_tail_list n V` | `hvx_vstu_bytes (4n) V` | `w15_store_tail` | **形状差异**：W15 的合同是"写 n 个 float"（`FloatArray::full(p, n, …)`），库的 `Q6_V_vstu_variable` 是"写 n 字节"；引理：`bytes_of_f32 (hvx_store_tail_list n (hvx_words V)) = hvx_vstu_bytes (4*n) V`，即两者写入的内存字节映像相同 |
| W15 | `agen`、`amap2`、`M32`、`bits32`、`of32` | `hgen`、`HvxModel.M32`、`HvxMem.bits32/of32` | `agen_hgen`、`w15_and`、`M32_same`、`bits32_same`、`of32_same` | 定义相同 |
| W06/W15 | `qcp_p_copy_HVX_Vector` | `qcp_p_copy_HVX_Vector`、`qcp_p_copy_HVX_VectorPair` | （无具名函数） | **合同层面差异**：W06 字节 lane（`UCharArray` 128），W15 `unsigned int` lane（`UIntArray` 32）。库按裁定 1 采用字节 lane；W15 的合同要换成字节视图，转换是 `hvx_words`（`bytes_words_bytes`、`words_bytes_words`） |
| W06 | `qcp_p_store_HVX_UVector_uint8_t`、`qcp_p_store_HVX_Vector_uint8_t` | `qcp_p_store_HVX_UVector_uint8_t`、`qcp_p_store_HVX_Vector_uint8_t` | （无具名函数） | 库的合同与 W06 的区别：①`undef` 余量用 `qcp_a0@pre + 128*sizeof(...)`；②**对齐 store 增加 `(size_t)p % 128 == 0`**（W06 没有，REPORT 1.A2）。真机行为见 `difftest` 的 `storea_mask` 组 |

## 视图引理（库里，`HvxModel.v`/`HvxMem.v`/`HvxViews.v`）
- `bytes_words_bytes`：`is_bvec 128 V -> bytes_of_words 32 (hvx_words V) = V`。
- `words_bytes_words`：32 个 `[0,2^32)` 的字 → 字节映像 → 字视图 = 原列表。
- `hvx_store_load_f32`：`hvx_store_f32 (hvx_load_f32 L idx) = sublist idx (idx+32) L`（经 `hvx_words_load_f32`）。
- `hvx_load_f32_bytes`、`hvx_load_i32_bytes`：加载 = 32 个元素的字节映像（`bytes_of_f32`、`bytes_of_i32`）。

## 没有做的
- W15 的 `hvx_cs_values`（`Extern Coq` 里声明，但不出现在任何 `hvx:*` 合同里，是 kernel 级复合函数）没有核对。
- W06 的 `hvx_lut_vtable`/`hvx_lut_vy`（同样只在 `Extern Coq` 里）没有核对；它们是 `hvx_vror`/`hvx_vshuffW`/`hvx_vlut32(or)` 的组合，各组成部分都已核对。
- `xnn_*` wrapper 不进库（用户 11-07 方案 b / 监督者 11-09 裁定），`xnn_abs/loadu/storeu/load_tail/store_tail` 的合同保留在 W15 里。
