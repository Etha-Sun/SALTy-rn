# 交叉核对报告（x86 统一库 vs 12 个已批准包）

生成：`python3 lib/x86/xcheck/xcheck_gen.py inventory.json <outdir>`（语句全部由各包合同原文和包的 Coq lane 库生成）；编译与 `Print Assumptions`：`lib/x86/check.py` 的 G8/G9。本文件的数字来自 `scratch/xc4/xc_manifest.json`（`tools/xc_summary.py`），最终以 `check.py` 的 `status.json` 为准。

## 统计（220 个引理文件，12 个包）
| 类别 | 数 | 含义 |
|---|---|---|
| eq | 120 | 包的具名函数等于库函数（含 W06 的 u64 视图 `split64`、W12 的 s8/u8 两份） |
| mem-load / mem-store | 33 / 45 | 内存合同：包的形状（exact-N、base+偏移、字节数组、W08 的 `(size_t)p-b`）对应到库的一般形式 |
| cex-rel / cex-eq | 14 / 5 | **反例**：包的合同在 NaN lane 上与硬件不符（19 个“包×函数”） |
| member | 1 | W02 `avx_mul_list` 属于库的 `ok_mul_ps` 关系（第一操作数优先的确定函数是关系的成员） |
| rel-in | 1 | W16：库关系 `R_mm256_mul_ps` 蕴含 W16 的包关系 `avx_mul_ok`（硬件行为⊆W16 合同，W16 的合同忠实） |
| eq-ex | 1 | 带“未定义位”的合同 |
自动证明 169，手写证明（`manual/`）51。`qcp_copy___m*`：27 条，其中 W06/W12 的 `___m128i/___m256i` 版本与库不同（W06 用 u64 数组，W12 用 `X` 变量名/资源顺序），形状对应由 `split64` 说明；其余逐字相同。11 条 `qcp_assert`/`unaligned_store_*` 按范围裁定排除（`unaligned_store_*` 在通用辅助库）。没有 PENDING 项（`PENDING.json` 为空）。所有引理 `Qed`，`Print Assumptions` 只允许标准白名单公理（检查在 `check.py` G9）。

## 反例清单（19 个，包的合同对 NaN lane 不忠实）
witness：第一操作数全 0，第二操作数全 `0x7FC00000`（第三个全 0）。真机（gcc/clang -O0/-O2）给 `0x7FC00000`（quiet 后的 NaN 操作数），合同给固定值：W07/W08/W10/W27 为 `0x7F800001`，W09 为 `0xFFC00000`。W07：`add_ps`、`mul_ps`；W08：128 位 `add/sub/mul`；W09：`sub/mul/fmadd/fmsub`；W10：`add/sub/mul/div`；W27：`mul`（256、128）、128 位 `add/sub`、`fmadd/fnmadd`。真机证据见 `REPORT.md` 第 1 节与 `logs/probe_cmp_gcc_O2.txt`；kernel 层面的可见性见 `e2e/REPORT-e2e.md`（W09 在 beta 为符号位 0 的 NaN 时可见）。

## 其他发现（前置条件不蕴含库的前置条件）
- **W09 `_mm256_slli_epi32`**、**W07 `_mm_srli_epi32` / `_mm_srli_epi64`**：合同对计数 `int a1` 没有下界；包的 Coq 函数用 `Z.shiftl/Z.shiftr`，负计数变成反方向移位，而硬件把计数按无符号读（≥ 位宽给 0），与库一致。反例：W09 X=[2;0;..], a1=−1：包 [1;0;..]，库 [0;..]；W07 srli X0=[1;0;0;0], a1=−1：包 [2;0;0;0]，库 [0;0;0;0]。立即数是编译期常量，kernel 里不可达，但合同在 a1<0 上不忠实。等式在库的前置条件 `0 <= a1 < 256` 上证明（`need_lp.json`），反例写在对应 manual 文件里（`xcx_*_neg`/`cex*`）。W06、W12 的合同带了界。
- 内存/对齐：W09 的 `_mm256_load_ps` 合同没有对齐前提（硬件要求 32 字节对齐），库带 `a0 % 32 == 0`。

## 证明方法要点（供复核）
- `Xtac.v`/`XLane.v`/`XFloat.v`：把已知长度（1/2/4/8/16/32）的列表拆成显式 lane，两边计算到逐 lane 表达式后用范围引理（`X86Range.v`）与 `bits_of_fp32 (fp32_of_bits z)=z` 收尾；`simpl` 对字面量移位很慢，先 `Z.shiftr_div_pow2`（W07 `storeu_si32/64`、`cvtepi8_epi32`、`packs_epi16` 曾因此超时）。
- 浮点（`XFloat.v` 与 manual）：`Bcompare` 与符号-幅值整数序的对应（W21 的 `key`/`x86_fgt`），`Bmult/Bsqrt` 在结果非 NaN 时与 NaN 选择器无关，NaN 选择器的结果为 `0xFFC00000`（W24/W27 sqrt、W02 mul、W16 mul 关系）。
- W16 `cvtepi32_ps`：复制 W16 `FpCompute.v` 的 `fp32_of_Z_normalize`（库里的 `l_cvtepi32_ps` 用 `binary_normalize`，可计算）。

## 局限
证明说明的是“包的具名 Coq 函数与库函数的关系”；库函数与硬件的关系是差分测试（证据，不是证明）。反例的“真机上执行该输入”用的是第 1 节的探针（gcc 11.4/clang 20.1.2，本机 AMD Zen 4）。
