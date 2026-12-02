最新维护（MSG-04，2026-11-13）：v1.6.7 候选和两次完整 common 门禁已完成（均 rc=0、86 项通过），全部宿主差分与旧 libm 记录逐字节一致。共享目标发布因本会话沙箱写范围限制尚未执行。详情见 [REPORT-v167.md](REPORT-v167.md)，监督者可运行 `publish-v167.py` 完成复制。新清单 SHA256：`c4fe67b3b18c9dd139fa4b83552b2c30bbefb4f08fba1877cf38f76aa21a5869`。以下历史报告保留。

---

# w30-intr-x86 报告（第一阶段 + 第二阶段）

**第二阶段结论（最新，监督者 01:40Z 之后）：完成。** 完整 `check.py` 从空目录运行 rc=0（见第 7 节）。第 0–6 节是第一阶段的原文，数字以第 7 节与 `status.json` 为准。

**结论：未完成（按计划只做第一阶段，已停下等监督者审）。** 第一阶段三项交付已齐：`inventory.json`、本报告第 1 节、`DESIGN.md`。第二阶段（写库、交叉核对、差分、`check.py`）没有开始。
**最重要的发现：** 已批准的 5 个包（W07、W08、W09、W10、W27）里共 19 个“包×函数”的合同，在 NaN lane 上与真机不符（合同给出一个固定 NaN 比特，真机给出别的），它们的证明是相对于这些不忠实合同做的。其余 x86 浮点与整数/洗牌合同在我的探针里与真机逐比特一致（没有找到非 NaN 的语义错误）。

## 0. 本阶段运行了什么

没有 `check.py`（第二阶段才有），下面是实际运行过的命令，都在 `work/` 下，rc 均为 0（除非写明）：

| 目的 | 命令 | 产物 |
|---|---|---|
| 盘点 | `python3 tools/build_inventory.py && python3 tools/finish_inventory.py` | `inventory.json`（101 个合同名、258 个“包×函数”条目、各包 Coq 文件 sha256） |
| 复制并编译各包 Coq lane 库（原包只读） | `python3 tools/mk_orig.py`（W12、W06 用 `mk_orig.py W12 W06`） | `scratch/orig/<包>/`、`logs/mk_orig_*.log` |
| 真机浮点网格 | `gcc -O2 -mavx2 -mfma hw/hw_f32.c`；`gcc -O0`；`zig cc -O0/-O2`（clang 20.1.2） | `hw/out_{gcc,clang}_{O0,O2}.txt`，每个构建 160718 行 |
| 编译器上下文探针 | `hw/hw_commute.c`（gcc -O0/-O2、clang -O2） | 见 3.1 |
| 浮点：各包自己的合同函数 vs 真机 | `python3 tools/probe_gen.py` → `python3 tools/probe_cmp.py gcc_O2` | `scratch/probe/*.raw`，`logs/probe_cmp_gcc_O2.{txt,json}` |
| FMA/二元运算 NaN 规则验证 | `tools/fma_nan_rule.py`、`tools/fma_sign.py`、`tools/bin_nan_rule.py`、`tools/cmp_builds.py` | 见 3.1 |
| 整数/洗牌/移位/打包：各包函数 vs 真机 | `python3 tools/intprobe.py gen && python3 tools/intprobe.py run && python3 tools/intprobe.py cmp`；负对照 `python3 tools/intprobe_neg.py` 后 `INTPROBE_HW=scratch/intprobe/hw_int_mut.out python3 tools/intprobe.py cmp` | `logs/intprobe_summary.json` |
| 差分覆盖扫描 | `python3 tools/cover.py` | `logs/coverage_scan.json` |
| 形状分类 | `python3 tools/classify.py` | `logs/classify.json` |

资源与进程：所有 coqc 都用 `timeout` 包住；最后确认没有残留 coqc/qcp（`ps` 为空）。没有改任何包文件、没有 git 操作。

**重试记录（如实）：** (1) 第一次浮点探针没有 `AUXLib.ListLib` 导入，`Znth` 找不到，补上后重跑；(2) FMA 的 36³ 三元组一次 `Compute` 打印 46656 项，coqc 栈溢出，改成按第一个操作数拆成 36 条 `Compute`；(3) `cvtepi32_ps` 的定义用 `fp32_of_Z = fp32_of_real (IZR z)`，`vm_compute` 求不出来，两个探针各挂死 10 分钟被我停掉并把这一项从第一阶段探针里去掉（DESIGN 4.3 给了第二阶段的做法）；(4) 整数探针 C 代码第一版括号不配对，改后重编。

## 1. 不一致清单（按严重程度排序）

### A（最严重）合同与真机在某些输入上不符：5 个已批准包、19 个“包×函数”

**现象。** 这些包的合同写成“结果 lane = 具名 Coq 函数”，而该函数对 NaN 结果返回一个固定比特：
- W07、W08、W10、W27 用 QCP FloatLib 的 `fp32_add/sub/mul/div` 与 `Bfma`，NaN 一律是 `fp32_nan` = **`0x7F800001`**（payload 为 1 的 *signalling* NaN，真机不会产生）；
- W09 自己定义 `x_nan` = **`0xFFC00000`**，对所有 NaN 结果一律返回它（`Lanes.v` 头部注释自己承认“真机传播被 quiet 的操作数 NaN”）。

真机（gcc 11.4/clang 20.1.2，-O0/-O2，MXCSR 默认）：有 NaN 操作数时结果是该 NaN 的 quiet 版本（payload 与符号保留），无 NaN 操作数而运算无效时是 `0xFFC00000`（Intel SDM Vol.1 表 4-7；4 个构建对 add/sub/mul/div 的 100% 行都符合，`tools/bin_nan_rule.py`）。

**证据**（36 个特殊值的全部两两组合，FMA 为全部三元组，`logs/probe_cmp_gcc_O2.txt`；“NaN 类不符”指两边都是 NaN 但比特不同，没有出现“一边 NaN 一边不是”的情形）：

| 包 | 合同函数 | 不符行数 / 总行数 | 代表性输入（a, b[, c]） | 真机 | 合同 |
|---|---|---|---|---|---|
| W10 | `_mm256_add_ps` | 722 / 1296 | 0, 0x7FC00000 | 0x7FC00000 | 0x7F800001 |
| W10 | `_mm256_sub_ps` | 722 / 1296 | 0, 0x7FC00000 | 0x7FC00000 | 0x7F800001 |
| W10 | `_mm256_mul_ps` | 728 / 1296 | 0, +Inf | 0xFFC00000 | 0x7F800001 |
| W10 | `_mm256_div_ps` | 728 / 1296 | 0, 0 | 0xFFC00000 | 0x7F800001 |
| W27 | `_mm256_mul_ps`、`_mm_mul_ps` | 728 / 1296 | 0, +Inf | 0xFFC00000 | 0x7F800001 |
| W27 | `_mm_add_ps`、`_mm_sub_ps` | 722 / 1296 | 0, 0xFFC00000 | 0xFFC00000 | 0x7F800001 |
| W27 | `_mm256_fmadd_ps`、`_mm256_fnmadd_ps` | 33108 / 46656 | 0, 0, 0x7FC00000 | 0x7FC00000 | 0x7F800001 |
| W07 | `_mm256_add_ps` | 722 / 1296 | 0, 0x7FC00000 | 0x7FC00000 | 0x7F800001 |
| W07 | `_mm256_mul_ps` | 728 / 1296 | 0, +Inf | 0xFFC00000 | 0x7F800001 |
| W08 | `_mm_add_ps`、`_mm_sub_ps` | 722 / 1296 | 0, 0x7FC00000 | 0x7FC00000 | 0x7F800001 |
| W08 | `_mm_mul_ps` | 728 / 1296 | 0, +Inf | 0xFFC00000 | 0x7F800001 |
| W09 | `_mm256_sub_ps`、`_mm256_mul_ps` | 660 / 1296 | 0, 0x7FC00000 | 0x7FC00000 | 0xFFC00000 |
| W09 | `_mm256_fmadd_ps`、`_mm256_fmsub_ps` | 30096 / 46656 | 0, 0, 0x7F800001（sNaN） | 0x7FC00001 | 0xFFC00000 |

（W09 的无效运算行是对的，因为 `0xFFC00000` 恰好是默认 NaN；它的不符全部来自“有 NaN 操作数”。）
（W10 的 `or/andnot/cmp_lt_os/blendv`、W07/W09/W21 的 `max/min`、W15 的 `and/or`、W24/W27 的 `sqrt`、W02 的 `mul`：在这个网格上与真机逐比特一致。）
（W16 的 `mul` 合同是关系 `avx_mul_ok`：真机每一行都满足它，它是忠实的，也是第二阶段 NaN 关系型合同的参照写法。）

**能否到达（spec.c 前置条件下）。** NaN 输入是可到达的：W10 的 spec.c 对 `input` 的每个 float 没有限制；W07 的 spec.c 明说“every ... float multiplier (NaN, Inf, denormal included) is allowed”；W09 只对 `beta` 加了“有限非零”（`[VEKTO-C-候选]`），对输入 `x` 没有限制；W27 的反例本来就在 finite 输入上，且“No NaN condition (C-017) is imposed”；W08 的 spec.c 没有 NaN 条件（未见）。无效运算（0×Inf）在有限输入下也可到达（W10 的 `mul(0,+Inf)` 不需要 NaN 输入，但需要 Inf 输入，同样是允许的）。

**与监督者 P-NaN 裁定（NOTICE-PNAN.md）的关系。** 即使某个包为了躲开 ISA 间的 NaN 分歧而采用 C-017（输入无 NaN；目前 12 个包里只有 W21 采用，它只用 `max`，合同本来就精确），NaN 仍然会由无效运算产生（0×Inf、Inf−Inf、0/0 在有限输入加溢出时也会出现），所以 A 类里“无效运算”行依然可达：W10/W07/W08/W27 的合同给 `0x7F800001`，真机给 `0xFFC00000`，仍然不符。W09 的合同在无效运算行上恰好是对的（`0xFFC00000` 就是默认 NaN），所以 W09 若再加上“输入无 NaN”，其合同在可达域上与真机一致（前提是链上其他 NaN 都由 x86 默认 NaN 产生，且没有别的合同引入非默认 NaN）；W09 现在没有这个条件，只限制了 `beta`。

**后果与待查。**
- 这些包的最终定理是“合同模型下的 kernel 等价”。合同给出的 NaN 比特不是真机的取值，所以定理迁移到真机需要一个额外论证：该 NaN lane 的比特之后不被位敏感地使用。
- W09 自己的 spec.c（第 7–15 行）就记录了这种位敏感性：最后的 `blendv` 看 NaN 的**符号位**，所以为 `beta` 加了条件；说明这不是纯理论问题。W07 在 ledger 的 `nan_policy` 里声称 `fmin/fmax` 在 magic-bias 加法之前把 NaN 清除，并由 `PreluCore.v` 的 `prelu_core_x86_rvv` 证明（我没有复核这个证明）。W10/W08/W27 的 ledger 里没有找到类似论证（未查证，列为待查）。
- 根因：这些包的差分测试对 add/sub/mul/div/FMA 采用“逐比特相等，或两边都是 NaN”（W07、W08、W09、W10、W27 的 ledger 都这么写），**这个比较在设计上看不见 NaN 比特不符**。所以“差分全部通过”不能说明合同忠实。

**我没有修改任何包。** 处理方式（接受并记入 ledger / 按关系型合同返工）见 DESIGN.md 的 D2，需要监督者裁定。

### B（中）合同与编译器上下文有关，不是单纯的“硬件行为”

- **W02 `avx_mul_ps`**：它写成确定函数，并断言“两个操作数都是 NaN 时第一个操作数的 payload 赢”（逐比特测试，harness 里通过）。真机 + 编译器实测（`hw/hw_commute.c`）：`_mm256_mul_ps(_mm256_loadu_ps(p), b)` 在 gcc 11.4 和 clang 20.1.2 的 `-O2` 下把 load 折进指令，交换了源操作数，返回 **b** 的 payload（`a=0x7FC00001, b=0x7FC00002` → `0x7FC00002`，SDM 的“第一个源操作数”规则给 `0x7FC00001`）；`-O0` 则返回第一个。`add_ps/mul_ps` 的 128 位版本同样。W02 的 kernel（`f32-vlrelu`）里 `mul(vx, vslope)` 当两者都是 NaN 时会碰到这一点（slope 是参数，spec.c 未排除 NaN）。W07 的头部注释已经意识到（“compilers may commute the operands”），但它的定义仍然是确定函数。
- **FMA 家族**：同一输入在 gcc -O0、gcc -O2、clang -O0、clang -O2 下 NaN 结果不同（`logs` 中 `tools/cmp_builds.py`：`fmadd` 4608、`fmsub` 11520、`fnmadd` 15552 行在四个构建间不一致，例如 `fmadd(0x7FC00000, 0xFFC00000, 0)` 在 gcc -O0 是 `0xFFC00000`，gcc -O2 是 `0x7FC00000`）。clang -O0 还会翻转 NaN 的符号（`fmsub` 的 c，`fnmadd` 的 a）。所以 W09/W27 的确定 FMA 合同对任何单一编译器都不是“硬件事实”，只是选了一个值。
- 所有构建的结果都落在同一个集合里（4 构建 × 46656 三元组 × 3 指令 100% 成立），这是 DESIGN 4.2 关系型合同的依据。

### C（中低）立即数/前置条件不一致（语义无误，但互相不可替换）

- `_mm256_extractf128_ps`：W02/W10/W15/W16/W21/W24/W27 要求 `imm == 1`，W09 要求 `0 <= a1 <= 1`；`_mm256_extracti128_si256`（W07）`0 <= a1 <= 1`。库统一为 `0 <= imm < 256`，用 `imm & 1`。
- `_mm256_slli_epi32`（W09）**没有范围前提**，其 Coq 定义 `xl_slli n a = if n < 32 then (a << n) mod 2^32 else 0` 对 `n < 0` 给出 `a >> |n|`，而硬件的计数是无符号，应给 0。立即数是编译期常量，所以不可达；但合同在负数上不忠实。（我的整数探针覆盖了 0..200 的立即数，W09 在其中与硬件一致。）
- `_mm_srli_epi32/epi64`：W06 前提 `a1 < 32/64`，W12 只要 `0 <= a1`，W07 无前提；三者在 `0 <= a1 < 256` 上都与硬件一致（探针 0..200）。
- `_mm256_cmp_ps` 等只支持一种谓词的包（W10 `imm == 1`），库里需要按谓词常量各自写合同。

### D（中低）表示/形状不一致（不是语义错误，但阻碍共享库）

heuristic 分类（`logs/classify.json`）：在 ≥2 个包里出现的 x86 名字共 45 个（含 4 个 `qcp_copy`，不含 `qcp_assert`），其中 **4 个逐字相同，10 个仅命名不同，9 个有细节差异（Coq 函数名/With 变量/前置条件），22 个形状不同**。
形状差异的来源：
1. **寄存器表示**：W06 用 `unsigned long long s[4]`/`UInt64Array`，其余 11 个包用 `unsigned int s[8]`/`UIntArray`；`qcp_copy___m128i/___m256i` 与 `set1_epi8`、`castsi256_si128`、`srli`、`storeu_*` 随之有 u64/u32 两版。
2. **读内存**：exact-N（W02/W09/W10/W15/W24 的 `loadu_ps`）、base+下标（W27、W21、W10 的 `loadu_si256`）、字节数组 + 字节偏移（W06 exact 32 字节；W12/W16 `p == b + i`）、`(size_t)p - b` 整除 4（W08）。
3. **写内存**：exact-N 的 `undef_full(p, N)`（W02/W15/W24/W27），`undef_full(p, m)` + 余量（W09/W10/W16，W06/W12 的字节版），`OutFloatArray` + `ib_write`（W08）。
4. **元素类型**：同一个 `_mm256_loadu_si256` 在不同包里读 `IntArray`、`UCharArray`、`CharArray`；`storeu_si256` 写 `CharArray`（W12 s8）或 `UCharArray`（W12 u8）。
5. **形参名**：规则工具给的 `a0 a1 …` vs 手改的 `a b p`；`qcp_assert` 的形参名 `c`（W06/W07/W08/W10/W16）vs `condition`（W12）。
6. **函数式 vs 关系**：W16 的 `mul` 用 `exists R, avx_mul_ok(...)`，其他包用确定函数。
7. **同一个 lane 运算有多个名字**：mul = `avx_mul_ps`(W02/W10/W27)、`x86_mul_ps`(W07)、`xl_mul`(W09)、`x_mul_lane`(W16)、`sse_mul_lanes`(W08)，共 5 套。
8. **Coq 依赖在包外**：W07 的 `x86_max/x86_min/sat8/sat16` 来自 `PreluSpec.PreluCore`；W21 的 `isnanb/key` 来自 `RmaxF32.Core`；W08 `IbSpec`；W12 `VclampSpec`；W16 `FpCompute`。统一库必须自包含，交叉核对要把这些依赖带进来。

### E（低）范围与分类

- 混进“x86 合同”里但不是 intrinsic 的：`unaligned_store_u16/u32`（W12，XNNPACK 有 C 函数体的辅助函数，按门禁最低要求第 6 条要执行原函数体做差分）；W21 的 `AvxLists.v` 里 `avx_reduce_list`（`xnn_reduce_max_f32` 的指令链）。我把它们从库范围里排除，在 DESIGN 0 节写明。
- `qcp_copy___m*` 是规则工具 R31 的辅助，不是 CPU 指令，不做差分。
- W12 有一个用户 11-09 批准的公理 `Hsz : sizeof(__m256i) = 32`；本库统一为 `struct { unsigned int s[N]; }`，QCP 是否能自己算出 sizeof 待第二阶段实测（DESIGN D5）。
- 差分覆盖：除 W06/W12（纯整数）外，各包的 harness/池生成器里都含 sNaN/qNaN/payload/±Inf/±0/非规格数/最大有限数（`logs/coverage_scan.json`；W07/W09/W15 的 `run.py` 里）。没有发现某个包缺少 NaN 类。真正的缺陷是比较方式（见 A 的根因），不是用例类别。

### F 没有发现的东西（同样重要）

- 非 NaN 的浮点语义：`max/min`（含双零、NaN 取第二操作数）、`cmp_lt_os`、`or/andnot/and/blendv`、`sqrt`、非 NaN 结果的 add/sub/mul/div/fma，在网格上与真机逐比特一致；没有符号零、非规格数、舍入的错误。
- 整数/洗牌/移位/打包：179 个“包×函数×立即数”组合 × 160 个向量（特殊值、随机、字节结构化）共 28640 个比较，**0 个不一致**（`logs/intprobe_summary.json`）。负对照：翻转硬件输出的 3 个字，比较器如期报 5 个包函数不一致（`tools/intprobe_neg.py`），说明比较器有区分力。
  覆盖：W06（14 个函数，含 `shuffle_epi8`、`subs_epi8`、`extract_epi8`、`srli_epi32/64`）、W07（49 个组合：`packs_epi16/32`、`cvtepi8_epi32`、`blendv_epi8`、`mullo`、`cmpgt`、`extract` …）、W09、W10、W12（min/max epi8/epu8、`srli`、`unpackhi_epi64`、`cvtsi128_si32`）、W02/W08/W15/W16/W21/W24/W27 的 `movehl/movelh/unpacklo/movehdup/cast/extract/insert`。
  **没有覆盖**（第二阶段做）：所有内存读写 intrinsic（loadu/storeu/maskload/loadl/storel/store_ss/loadu_si64 等）、`cvtepi32_ps`、`max_ss`、`set1_*`、`setzero`、`broadcast` 以外的构造函数。

## 2. 统计（第一阶段）

- 库范围：98 个名字 = 94 个 intrinsic + 4 个 `qcp_copy___m*`。其中 62 个确定型纯函数、20 个内存型、7 个 NaN 关系型（`add_ps`/`mul_ps` 256+128，`fmadd/fmsub/fnmadd`）、3 个确定型但依赖 SDM 的 NaN 规则（`sub_ps/div_ps`）、2 个带“未定义位”（`castps128_ps256`、`_mm_undefined_ps`）、4 个 copy。
- 在 ≥2 个包里出现的：45 个名字（4 逐字相同 / 10 仅命名 / 9 细节 / 22 形状）；只在 1 个包里出现的 53 个 intrinsic。
- **第二阶段要给的“直接可证等价 / 仅命名或形状不同 / 有语义差异”三类统计，现在只能给初步结果**：有语义差异（NaN lane）19 个“包×函数”（A 节：W10 4、W27 6、W07 2、W08 3、W09 4）；W16 的 `mul` 关系型忠实；本阶段已经执行过的其余浮点/整数函数在真机上与合同一致，是否能在 Coq 里证明等于库函数要第二阶段才知道。

## 3. 方法与证据细节

### 3.1 浮点网格

36 个值：±0；±Inf；`7FC00000 FFC00000 7F800001 FF800001 7FFFFFFF FFFFFFFF 7FC12345 FFC12345 7F812345 FF812345 7FA00000 FFA00000`（各类 NaN）；`00000001 80000001 007FFFFF 807FFFFF 00400000 80400000`（非规格数）；`00800000 80800000 7F7FFFFF FF7FFFFF`（最小规格、最大有限）；`±1 ±2 0.5 3 2^23 2^24 0x3F7FFFFF 0x3F800001`。
`hw/hw_f32.c` 每个操作用 `noinline` 函数包一层并检查 8 个 lane 一致，输出 `<op> <a> <b> <c> <r>`。操作：`add sub mul div max min cmplt and or andnot sqrt`（256 位），`add128 sub128 mul128 max128 min128`，`fmadd fmsub fnmadd`（三元组），`cvtepi32_ps`（14 个整数边界）。
各包的 Coq 合同函数（具名列表函数，把同一个值广播到 8/4 个 lane）用 `vm_compute` 求值，由 `tools/probe_cmp.py` 与真机比较并分类 EXACT / NAN-CLASS / MISMATCH。**MISMATCH 为 0**；NAN-CLASS 即 A 节表。
FMA/二元运算 NaN 规则的验证、四个构建之间的差异：`tools/fma_nan_rule.py`、`tools/fma_sign.py`、`tools/bin_nan_rule.py`、`tools/cmp_builds.py`。
局限：只测了 gcc 11.4 与 clang 20.1.2、-O0/-O2、一台 CPU（本机支持 AVX2/AVX-512/FMA）；`-O3`、其他版本、其他 CPU 的 FMA 微码行为没测，第二阶段会加 `-O3`、load 折叠、操作数交换、常量传播四类调用上下文。

### 3.2 整数探针

`tools/intprobe.py` 的 42 个测试：每个包的列表级函数都用该包自己的 Coq 定义求值（W06 通过 `to64/from64` 在 u32 与 u64 lane 之间转换），硬件侧是 gcc `-mavx2 -O1` 的真实 intrinsic。输入是 160 个向量（20 个特殊值、随机、字节结构化混合），带立即数的操作遍历 `0 1 7 8 16 31 32 33 63 64 200`（`extract_epi8` 为 0..15，`extract*128` 为 0、1）。

### 3.2b 差分用例数的来源

`inventory.json` 里 `packages.<包>.profile.difftest_cases` 是各包 ledger/harness 里**记录**的用例数（W02 38207、W24 29207、W27 每个算术操作 ≥19800、W16 每类 6000、W09 每个操作 500 …），不是我重跑得到的。第二阶段由 `check.py` 重跑并重新生成。`difftest_coverage_scan` 是对 harness 源码里十六进制字面量的静态扫描（有无 sNaN/qNaN/payload/±Inf/±0/非规格数/最大有限/整数边界/随机），是粗略下界。

### 3.3 版本与哈希

被读取的原文件的 sha256 在 `inventory.json` 的 `packages.<包>.contract_files / coq_files`。本阶段没有写任何包内文件，复制出来编译的副本在 `scratch/orig/`。

## 4. 第二阶段计划（待审完设计后执行）

1. 写 `lib/x86/X86Lib.v`（lane、关系、向量级）与 `x86_contracts.h`（含内存变体、关系型合同、`qcp_copy`）。每个 lane 运算一个具名函数；NaN 关系型指令同时给 `l_*`、`ok_*`、`okb_*` 与等价引理。
2. 交叉核对引理：对 12 个包的每个具名 Coq 函数，证明等于库函数（形状不同的只在函数层面证，另写文字说明），或给出反例并在真机上执行。A 类的 19 个函数预期会得到“反例（NaN lane）”这一类结论，并给出每个输入在 spec.c 下是否可达。
3. 差分测试：用例取各包用例并集 + 本阶段网格 + 整数边界；gcc/clang × -O0/-O2/-O3 × 四种调用上下文；关系型指令用 `okb` 判定；内存 intrinsic 用 `mmap` + `PROT_NONE` 页检查不越界（W02/W27 已有写法，可复用）。
4. `lib/x86/check.py`：`--jobs 32 --run-dir <空目录>`，重新编译库、重生成差分数据并重跑、编译全部引理、对每个终极引理 `Print Assumptions`，status.json 记录完整命令行；rc=0 才算通过。

## 5. 需要监督者裁定

见 DESIGN.md 第 7 节 D1–D5。第二阶段最依赖 **D1**（NaN 关系型）与 **D2**（已批准包如何处置）。

## 7. 第二阶段进展（中间状态，监督者 23:50Z 之后）

**结论（当前）：未完成。** 库、差分、通用辅助库、整核 NaN 差分已完成；交叉核对引理仍在补全，最终 `check.py` 全量运行（含交叉核对）尚未做。

已完成并验证（`python3 lib/x86/check.py --jobs 32 --run-dir <空目录> --skip-xcheck` 的开发运行，gate G0–G7、G9b、G10 通过；G3 在修正后单独验证通过；全量运行待交叉核对完成后做）：
- **统一库** `lib/x86/`：`X86Base.v`（lane 语义，按 SDM 伪代码，不用 QCP `fp32_*`）、`X86Range.v`、`X86Lib.v`（87 个寄存器级 intrinsic + 内存函数，由 `tools/ops.py`+`tools/gen_lib.py` 生成）、`x86_contracts.h`（QCP 合同；NaN 关系型 7 个：`add/mul`（128、256）、`fmadd/fmsub/fnmadd`；按元素类型的内存变体由宏选择；QCP 前端在两种变体配置下解析通过，生成的 goal 对 X86Lib 编译通过）。纳入了 13 个在开发包的名字（裁定 18）。
- **差分**（`lib/x86/difftest/`）：寄存器级 86 个函数，30600 个用例、243000 次观察（gcc/clang × -O0/-O2/-O3，算术类 ×{loop, noinline 寄存器, 三种 load 折叠上下文}），Coq `vm_compute` 逐比特（确定型）或关系成员（NaN 关系型）证明；内存类 2640 例（保护页 + 框架检查）；负对照通过。
- **通用辅助库**（裁定 6）`lib/common/`：`unaligned_store_u16/u32` 的合同与 `CommonLib.v`；差分**执行原函数体**（pinned XNNPACK 的 `unaligned.h`），954 例 0 差异。
- **D5（Hsz）实测**：QCP 对统一结构体形式 `struct { unsigned int s[8]; }` 也不计算 sizeof，只在 VC 里留下 `sizeof("__m256i") = 32`（`CNotation.sizeof_struct_type` 是 Parameter）。库合同本身不使用寄存器结构体的 sizeof，所以只有对 `__m256i*` 做指针算术的 kernel 才需要 Hsz；已批准的 W12 维持不变。
- **整核端到端 NaN 差分（裁定 20，W02/W09/W27）**：见 `e2e/REPORT-e2e.md`。要点：W02 无可见差异（233,680 例）；**W09 在 beta 为符号位 0 的 NaN 时有可见差异**（16,636 例；beta 有限非零——spec.c 的候选条件内——无差异；beta=±Inf、±0 也无差异）；W27 按 NaN 比特无可见差异，但 **gcc -O2 默认的 -ffp-contract=fast 在 128 位路径融合 mul+add/sub，产生可见差异**（21,959 例，加 `-ffp-contract=off` 消失）——x86 一侧需要与 NEON 一侧相同的 `-ffp-contract=off` 前提并由门禁检查。读 NaN 比特的操作清单与 W09 blendv 符号位分析在该文件里（blendv 选择子是 `x*beta` 的符号位，是三个 kernel 里唯一会让 NaN 符号可见的操作）。
- 设计偏差说明：裁定 1 要求寄存器 cell 与 lane 同宽；x86 的 `__m128i/__m256i` 在不同指令里有 8/16/32/64 位元素，统一用 32 位 cell（11/12 个已批准包已如此），其余元素宽度在具名 Coq 函数里拆字节，W06 的 u64 形式作视图（`split64`）。

**交叉核对已完成**（`lib/x86/xcheck/`，报告 `REPORT-xcheck.md`）：12 个包、220 个引理文件，**全部编译通过**，其中自动证明 169、手写证明 51（`manual/`）；没有 PENDING 项、没有 Admitted；`Print Assumptions` 只出现白名单里的标准公理。类别：等价 120、内存合同 78（加载 33、存储 45）、NaN lane 反例 19（W07 2、W08 3、W09 4、W10 4、W27 6，witness 为 0 与 0x7FC00000）、W02 `mul` 属于库关系（member）、W16 库关系蕴含包关系（rel-in，W16 的合同忠实）、未定义位 1。另有两类**前置条件不一致**发现（语义无误但互不蕴含）：W09 `_mm256_slli_epi32`、W07 `_mm_srli_epi32/epi64` 的合同对计数 `int a1` 没有下界，包的 Coq 函数在 a1<0 时变成反向移位，硬件（以及库）给 0；反例写在对应 manual 文件里，等式在库的前置条件 `0 <= a1 < 256` 上证明；W09 `_mm256_load_ps` 合同缺 32 字节对齐前提。

**最终命令、退出码、运行目录：** `python3 lib/x86/check.py --jobs 32 --run-dir scratch/run5`（日志 `logs/check_run5.log`，`scratch/run5/status.json` 记录完整命令行），**rc=0**，约 9 分钟（2026-11-10 03:57–04:06Z）。gate：G0 环境记录；G1 生成的库与入库文件逐字节相同；G2/G2b 库编译、无 Admitted/Axiom/Parameter/admit；G3/G3b QCP 前端在两种变体配置下解析合同头、生成的 goal 对 X86Lib/CommonLib 编译通过；G4 寄存器级 86 个函数、30600 例、243000 次观察（gcc/clang 的 -O0/-O2/-O3，含 load 折叠上下文），Coq 逐比特/关系成员证明；G5 内存类 2640 例（保护页、框架检查）；G6 通用辅助库（执行原 `unaligned_store_u16/u32` 函数体，954 例）；G7 负对照（篡改一个硬件数据必须使 Coq 检查失败）；G8 交叉核对（包的 Coq 库由原包文件逐字节复制后编译）；G9/G9b `Print Assumptions` 白名单；G10 覆盖。库文件 sha256 在 status.json 的 `lib_sha256`。

**重试记录：** 本轮第一次完整运行（run1）因 G3 的预处理文件名含 `.`（Coq 拒绝）与 `Print Assumptions` 解析把 `Warning:` 行当成公理而失败，修正门禁脚本后重跑；run3 因 XLane.v 里一个残留的 `admit` 策略被 G2b 拦下，删除后重跑（run4 又因 G9 解析问题失败，run5 通过）。子任务（交叉核对手写证明三组 + 整核 NaN 差分）在本轮内全部完成，没有依赖进程退出后的后台作业；最后确认无残留 coqc。

**监督者裁定的落实：** 32 位 cell 偏离写入 DESIGN 6b；`-ffp-contract=off` 前提写入 DESIGN 6b（x86 融合乘加类合同，以及分开的 mul/add 合同）；Hsz 实测结论写入 DESIGN；整核 NaN 差分结果保留在 `e2e/REPORT-e2e.md`，不扩大范围；通用辅助库在 `lib/common/`。

**未做 / 已知局限：** (1) 差分只在一台 AMD Zen 4、gcc 11.4 与 clang 20.1.2（zig）上做，没有 Intel，没有 -O3 之外的其他版本；(2) `-ffp-contract` 前提只在 DESIGN 里写明，库的 check.py 没有检查使用方的编译命令行（那是各包门禁的事，需监督者安排）；(3) shim 头与规则工具配置未落地（裁定 8，由监督者安排）；(4) 库函数与硬件的关系是差分证据，不是证明。

## 6. 文件清单

`inventory.json`、`DESIGN.md`、本报告、`hw/`（真机 harness 与输出）、`tools/`（全部脚本）、`logs/`（探针与分类输出）、`scratch/`（复制的 Coq 副本、探针中间文件，可删）。
