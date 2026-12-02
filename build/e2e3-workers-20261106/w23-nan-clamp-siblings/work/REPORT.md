# W23 报告：XNN-005（候选）兄弟排查——钳位写法导致 NaN 变成有限值

## 结论

**完成（分析与可复现反例，无 QCP 证明）。** XNN-005 的机制（变量在前的 `xnn_max_f32/xnn_min_f32` 或其 intrinsic 在 x86 与标量路径上把 NaN 换成常量操作数）**不限于 f32-vexp**：同一类写法还让 gemm/igemm/dwconv/vmulcaddc 的 sse 与 scalar minmax 内核、x86 与标量的 rmax/rmin/rminmax 归约、wasm-x86 风格的 velu 把 NaN 变成有限值或 ±inf（均已实测）；f32-vlog 是**另一种机制**（指数域提取把 NaN 的指数 255 当成 128）。vtanh、vsigmoid、vgelu、vapproxgelu、vsin、vcos、vhswish、vlrelu、vclamp、vsqrt、vrsqrt、vrnd 实测全部传播 NaN。W19 的交换写法 `xnn_min_f32(hi, xnn_max_f32(lo, x))` 在 x86-gcc、x86-clang、aarch64（qemu）上让全部 f32-vexp 变体传播 NaN，且对所有非 NaN 输入逐比特不变（x86 全 2^32 非 NaN 比特模式）。**XNNPACK 没有书面的 NaN 传播承诺**，只有 vtanh 与 vrsqrt 的 `special_values` 测试显式断言 NaN→NaN；随机测试和算子层测试从不生成 NaN 输入（理由见 §5）。

按 LESSONS L3，"NaN 的行为属于未规定"这一条由监督者裁定；我的建议见 §7。原始的"vexp 与参考语义（NaN 或两边都是 NaN）不等价"的结论保留不变。

## 1. 命令、退出码、目录、日志

工作目录：`/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w23-nan-clamp-siblings/work`。XNNPACK 在 `867d5a3447`，`git status` 干净（没有修改任何原文件）。编译器：x86-gcc = gcc 11.4.0 `-O2`；x86-clang / aarch64 / wasm = zig cc（clang 20.1.2）`-O2`；aarch64 运行在 `qemu-aarch64-static`；wasm 为 `wasm32-wasi` + node v24.15.0（V8 的 WASI）。

| 步骤 | 命令（均在 `work/` 下） | rc | 日志 / 产物 |
|---|---|---|---|
| unary 探针 x86-gcc / x86-clang / aarch64 | `python3 harness/run_all.py <target> all` | 0 | `logs/run_x86gcc.log`、`run_x86clang.log`、`run_x86clang_avx512.log`、`run_aarch64.log`；`logs/probe/<target>/*.tsv` |
| 补充 unary（vabs 等）| `scripts/run_extra_unary.sh` | 0 | `logs/run_extra_*.log` |
| gemm/igemm | `scripts/run_gemm_all.sh` | 0 | `logs/run_gemm_*.log`、`logs/gemm/*`、`logs/gemm_summary.tsv` |
| dwconv/vmulcaddc | `scripts/run_misc_all.sh` | 0 | `logs/run_misc_*.log`、`logs/misc/*`、`logs/misc_summary.tsv` |
| 归约 rmax/rmin/rminmax | `scripts/run_red_all.sh` | 0 | `logs/run_red_*.log`、`logs/red/*`、`logs/red_summary.tsv` |
| wasm simd / relaxed | `scripts/run_wasm_all.sh` | 0 | `logs/run_wasm_simd.log`、`run_wasm_relaxed.log`、`logs/probe/wasm-*` |
| 注册行 / 调用点扫描 | `scripts/scan_sites.sh`、`scan_calls.py`、`config_regs.py`、`classify_calls.py`、`family_table.py` | 0 | `logs/calls_all.txt`（738 个调用点）、`calls_classified.txt`、`config_regs.txt`、`family_table.tsv` |
| Task 4 构造修复副本 | `python3 scripts/make_fixed.py` | 0 | `variants/fixed/f32-vexp/gen/*.c`、`logs/make_fixed.log`（155 处改写，与原件 155 处一致）|
| Task 4 修复版 NaN 探针 + 差分哈希 | `bash scripts/run_fix_all.sh`（单实例，从空 `logs/hash/` 开始）| 0 | `logs/probe/*-fixed/`、`logs/hash/*.tsv`、`logs/run_hash_*.log`、`logs/cmp_hash.log`、`logs/cmp_probe.log` |

说明：
- 第一次跑 `run_fix_all.sh` 时因我误起了两个并行实例，同一 obj 目录里互相删除 exe，x86-gcc/x86-clang 的 fixed 哈希日志出现 `FileNotFoundError`。我把当时产生的 6 个 `logs/hash/*.tsv` 移到 `logs/hash-raced-discarded/`（不作为证据），确认没有残留进程后，单实例从头重跑，结果以重跑的为准。
- `logs/gemm/*` 与 `logs/probe/*` 中有 73 + 59 个 `.fail` 文件，都是早期（gemm 未对齐 `_Alignas(64)`、clang avx512 缺 `-mevex512`、ISA 正则漏匹配 `.c`）失败留下的，每个都已被更新的同名 `.tsv` 取代；`misc`、`red` 下没有 `.fail`。
- qs8/qu8-vcvt 的 "NaN→整数" 没有实测。整数输出里没有 NaN，不属于"NaN 变成有限值"的问题，是否算缺陷是设计问题（C 的 float→int 转换在 NaN 上本来就是 UB，sse2 版 `_mm_min_ps(vx, voverflow_max)` 把 NaN 送到上限）。标注为"读码推断，未测"。

## 2. 修改清单

- **没有修改任何 XNNPACK 原文件，也没有修改仓库其他文件。**所有写入都在 `work/`：
  - `harness/`：驱动与运行脚本（`drv.c`、`hashdrv.c`、`gemm_drv.c`、`misc_drv.c`、`red_drv.c`、`run_*.py`、`summarize*.py`、`cmp_*.py`）。
  - `scripts/`：扫描与分类脚本。
  - `variants/fixed/`：Task 4 的修复副本。由 `scripts/make_fixed.py` 用一条固定正则对 `src/f32-vexp/gen/*.c` 做机械改写（`xnn_min_f32(xnn_max_f32(Z, vm127), v128)` → `xnn_min_f32(v128, xnn_max_f32(vm127, Z))`，与 W19 `b_fixed.patch` 同一写法）。原件 sha256 记录在 `logs/make_fixed.log`，副本 sha256 见 §4。这不是 QCP 证明管线里的改写，不进入任何包。
- 没有新增条件、没有新增 shim、没有规则工具输出。

## 3. Task 1：f32-vexp 各变体对 NaN 的输出

探针方法：编译原版 `gen/*.c`，把 7 种 NaN（`7fc00000`、`ffc00000`、`7f800001`、`ff800001`、`7fffffff`、`ffffffff`、`7fc12345`）放到每个 lane 位置、批长 1..129 共 18 种，记录输出比特集合。`NaN->0` 表示全部情形输出 `00000000`。

| 变体 | 实测环境 | NaN 输出 | 在 config 中被选中吗（`src/configs/unary-elementwise-config.c`）|
|---|---|---|---|
| `scalar_exp`（libm）| x86-gcc、aarch64 | 传播 | **没有注册**（grep 无）|
| `scalar_rational_3_2_div` | x86-gcc、x86-clang、aarch64 | **→ +0.0** | 1355（ARM32 无 neon 时）：`xnn_f32_vexp_ukernel__scalar_rational_3_2_div_u4`；1393（`[if XNN_ENABLE_SSE2]` 块内的无条件回退）：同上；1407（`[else]` 块，HVX 条件失败时）：同上 |
| `sse2_rational_3_2_div` | x86-gcc、x86-clang | **→ +0.0** | 1385：`if (!consistent_arithmetic && (hardware_config->arch_flags & xnn_arch_x86_sse2))` → `xnn_f32_vexp_ukernel__sse2_rational_3_2_div_u16` |
| `sse2fma_rational_3_2_div` | x86-gcc、x86-clang | **→ +0.0** | 1388：`if (consistent_arithmetic && (... & xnn_arch_x86_sse2))` → `..._sse2fma_rational_3_2_div_u8` |
| `avx_rational_3_2_div` | x86-gcc、x86-clang | **→ +0.0** | 1379：`if (!consistent_arithmetic && hardware_config->arch_flags & xnn_arch_x86_avx)` → `..._avx_rational_3_2_div_u24` |
| `fma3_rational_3_2_div` | x86-gcc、x86-clang | **→ +0.0** | 1373：`if (hardware_config->arch_flags & xnn_arch_x86_fma3)` → `..._fma3_rational_3_2_div_u32` |
| `avx512f_rational_3_2_div` | x86-gcc、x86-clang | **→ +0.0** | 1367：`if (hardware_config->arch_flags & xnn_arch_x86_avx512f)` → `..._avx512f_rational_3_2_div_u16` |
| `avx512f_rational_3_2_nr` | x86-gcc、x86-clang | **→ +0.0** | **没有注册**（config 里只有 div 版）|
| `neon_rational_3_2_div` | aarch64（qemu）| 传播 | 1352（ARM32 neon）、1359（ARM64）：`..._neon_rational_3_2_div_u16` |
| `wasmsimd_rational_3_2_div` | wasm32-wasi（node）| 传播（`wasm_f32x4_max/min` 按规范传播 NaN）| 1397：`[elif XNN_ARCH_WASMSIMD \|\| XNN_ARCH_WASMRELAXEDSIMD]`，relaxed 构建也用这一个内核，没有 relaxed 专用版 |
| `hvx_rational_3_2_div` | **未实测** | **[未验证]** 读码：第 72、104、167…行（共 12 处）与受影响的 x86 内核同为 `xnn_min_f32(xnn_max_f32(vz_prime, vm127), v128)`，映射到 `Q6_Vsf_vmax_VsfVsf(a,b)` / `Q6_Vsf_vmin_VsfVsf`。结果取决于 HVX 浮点 max/min 对 NaN 的规则，我没有找到可核对的权威来源，也无法运行（W03：QEMU 7.2 与 11.1.3 都不能执行 HVX 浮点内核）| 1403：`if (hardware_config->arch_flags & xnn_arch_hvx)` → `..._hvx_rational_3_2_div_u128` |

要点：
- 机制：`xnn_max_f32(a,b)` 在 x86 SSE/AVX（`_mm*_max_ps`）和标量（`a > b ? a : b`，`f32-scalar.h:75-83`）上，任一操作数为 NaN 时返回**第二个**操作数；`vz_prime`（含 NaN）作为第一个操作数，被换成常量 `vm127 = -127`，随后 `min` 再保持这个常量，最终 `2^-127`-级的结果被下游处理成 `+0.0`。NEON 的 `vmaxq_f32/vminq_f32` 传播 NaN，所以 aarch64 向量版不受影响，但标量版在 aarch64 上同样出错（`a > b ? a : b` 是 C 语义，与架构无关）。
- 影响面：x86 上 config 实际会选的是 fma3/avx512f（带对应 CPU 特性时），或者 avx/sse2/sse2fma（按 `consistent_arithmetic` 与 CPU 特性）；它们全部受影响。ARM64 的 NEON 版不受影响。**同一 `xnn_f32_vexp` 算子在 x86 与 ARM 上对 NaN 输入给出不同结果**。
- 注册行里的变体只有 `rational_3_2_div`。`scalar_exp` 与 `avx512f ... nr` 虽然测到了（前者传播，后者出错），但不会被 config 选中。

## 4. Task 4：W19 交换写法的验证

修复副本 `variants/fixed/f32-vexp/gen/*.c`（155 处改写，11 个文件，`scalar_exp` 无改写点）。副本 sha256 前 16 位：

```
avx-rational-3-2-div  92a174d946305c55    avx512f-div  257d6546177dd429    avx512f-nr  f933205b9e4582bc
fma3-div  18fe62c6f4ce6654    hvx  714f0b372914dd2d    neon  4e5431b70cdb20ff
scalar-exp  bc95e3d673b0b33d（无改动）    scalar-rational-div  1b5dd3d507f471d7
sse2fma  d20892c99247438c    sse2  b4b9d8f584dc09e4    wasmsimd  9318f3f7589f2574
```

结果（不含任何性能结论）：

- **NaN 探针（同 §3 的方法）**：x86-gcc 29 个函数、x86-clang 29 个函数、aarch64 11 个函数，**NaN→非 NaN 为 0**（`logs/summary_fixed_raw.tsv`）；原版 x86-gcc 在同一批 vexp 内核上是 26/29 出错，aarch64 标量 4/11 出错。
- **非 NaN 特殊输入**（±inf、±0、±FLT_MAX、非规格数、±0.25、±1、±3、±10、±100、±200、±2^31 共 23 种 × 全部位置/批长）：原版与修复版输出逐比特相同（x86-gcc 638、x86-clang 638、aarch64 242 个（kernel,输入）对，不同 0；`logs/cmp_probe.log`）。NaN 输入的输出集合发生变化的对数为 182 / 182 / 28，正好是 26×7、26×7、4×7（受影响内核数 × NaN 变体数）。
- **差分哈希（所有非 NaN 的 float 比特模式）**：对每个函数，对输入 `0..2^32-1`（跳过 NaN）按批长 1021 分块调用，输出比特做 FNV-1a 哈希，原版与修复版比较（`harness/hashdrv.c`、`run_hash.py`、`cmp_hash.py`）。
**哈希结果（`logs/cmp_hash.log`，`logs/hash/*.tsv`）：**

| 目标 | 函数数 | 哈希相同 | 不同 | 非 NaN 输入数 n |
|---|---|---|---|---|
| x86-gcc（`-O2`，全 2^32） | 29 | 29 | 0 | 4278190082 |
| x86-clang（zig cc，全 2^32） | 29 | 29 | 0 | 4278190082 |
| aarch64（qemu，步长 251 抽样） | 11 | 11 | 0 | 17044582 |

x86 的 n + 跳过的 NaN 位型（2×(2^23−1)=16777214）= 2^32，说明覆盖完整。结论：W19 的交换写法在所有非 NaN 输入上与原版逐比特一致，只改变 NaN 输入的结果。

本节数据经过两次返工，旧结果均已丢弃：(1) 曾有两个 `run_fix_all.sh` 实例并发，在同一 obj 目录互相删除可执行文件，该轮哈希作废（`logs/hash-raced-discarded/`）；(2) 干净重跑后发现 `hashdrv.c` 在末尾批次因 NaN 的 `continue` 漏了最后一次 flush，少测 987 个输入（−inf 附近的最大负数），原版与修复版同样漏测，旧哈希虽然相同但覆盖不全（旧 tsv 在 `logs/hash-incomplete-tail/`，不作证据）；已在循环后补 flush 并重跑，上表是该次结果。

局限：aarch64 只做了步长 251 的抽样；wasm 修复版没有运行（wasmsimd 版原版本来就传播 NaN，改写只改变参数顺序）；HVX 修复版没有运行。

## 5. Task 2：其他模板的扫描

方法：先对 `src/` 下全部 `xnn_max_f32/xnn_min_f32`、`_mm*_max/min_ps`、`vmaxq/vminq`、`wasm_f32x4_(p)max/min`、`math_max/min_f32`、`Q6_Vsf_vmax/vmin` 调用点做机械扫描（738 个，`logs/calls_all.txt`），按"变量在前 / 常量在前 / 两个操作数都由变量派生"分类（`logs/calls_classified.txt`），再对每个有嫌疑的族编译原版 gen 源并实测。

### 5.1 一元算子（实测，`logs/family_table.tsv`、`summary_x86gcc.tsv`、`summary_other.tsv`）

| 模板 / 文件 | 钳位写法 | 实测 | 最小反例 | 注册行 |
|---|---|---|---|---|
| f32-vexp `rational-3-2.c.in` | `min(max(vz', vm127), v128)`，变量在前 | **受影响**（§3）：x86 全系列与标量 → `+0.0` | 任意 NaN 输入，批长 1 即可 | §3 |
| f32-vlog `rational-3-3.c.in` | **没有 min/max 钳位**；`xnn_signed_getexp_f32` 用整数位运算取指数，NaN/Inf 的指数域 255 被当成 128 | **受影响（另一种机制）**：sse2、sse2fma、avx2、fma3（div 与 nr）、scalar、neon、wasmsimd 的 NaN 输入 → `0x42b1903f`（≈ 88.7817 = 128·ln2 的近似）；`avx512f`（div、nr）传播 | 任意 NaN，批长 1；与 `+inf` 的输出一致（都被指数 128 + 尾数吃掉） | 1423（neon）、1430（arm64 neon）、1438（avx512f，**不受影响**）、1444（fma3）、1450（avx2，`!consistent_arithmetic`）、1456（sse2）、1459（sse2fma）、1464（scalar 回退）、1468（wasmsimd）、1474（hvx，未测）|
| f32-vtanh `rational-9-8.c.in` | `vx = min(vmax_x, vx); vx = max(vmin_x, vx)`，**常量在前** | 传播（全部 x86、aarch64、wasm 变体）| — | — |
| f32-vsigmoid | 模板里没有 min/max 钳位（用 `rr2-p5` 的 magic bias、`cutoff` 比较与选择）| 传播 | — | — |
| f32-velu | x86/neon：`max(vsat_cutoff, vx*vprescale)`，常量在前，符号位选择后的乘法让 NaN 传回 | x86、aarch64 全部传播；**wasm x86 风格与 relaxed（`wasmsimd_x86_rr2_*`、`wasmrelaxedsimd_*rr2_p6*`）：符号位为 1 的 NaN（`ffc00000`、`ff800001` 等）→ `-1.0`（`bf800000`）**，符号位为 0 的 NaN 传播 | 输入 `ffc00000` | 模板第 19 行 `WASM_F32X4_MAX={"ARM":"wasm_f32x4_max","X86":"wasm_f32x4_pmax","RELAXED":"wasm_f32x4_relaxed_max"}`，第 70/152 行 `MAX(vsat_cutoff, vx*vprescale)`。`wasm_f32x4_pmax(a,b) = a < b ? b : a`，NaN 在第二位时返回第一位（常量）——与 x86 `max_ps(a,b)`（返回第二位）**相反**，所以"常量在前"的写法在这个 flavour 里反而丢 NaN。X86 flavour 注册在 `[elif XNN_ARCH_WASMSIMD …]` 块（见 `config_regs.txt`）|
| f32-vgelu / vapproxgelu | `min(vmax_x, vx_orig)` 再 `max(vmin_x, vx)`，常量在前 | 传播 | — | — |
| f32-vsin / vcos | `min(vx, pi - vx)`、`max(vx, -pi - vx)`，两个操作数都由 vx 派生 | 传播 | — | — |
| f32-vhswish / vlrelu / vclamp / vabs / vsqrt / vrsqrt / vrnd | — | 传播 | — | — |
| vclamp `sse.c.in` 模板 | 变量在前 | **死模板**：不在 `scripts/generate-f32-vclamp.sh` 中，没有生成的 `gen/` 文件，也没有注册 | — | — |

**为什么 vtanh 不受影响**（解释 W13 的"NEON 与 FMA3 在 2^32 输入上逐比特相同"）：vtanh 用 `vx = min(vmax_x, vx); vx = max(vmin_x, vx)`，常量在前、变量在后。x86 `min/max` 在 NaN 时返回第二个操作数，也就是 NaN；标量 `a < b ? a : b`、`a > b ? a : b` 在 `a`=常量、`b`=NaN 时比较为假，返回 `b`，同样是 NaN。NEON 直接传播 NaN。所以三条路径一致。这与 vexp 的写法（`min(max(vz', vm127), v128)`，变量在前）恰好相反，而 W19 的修复只是把 vexp 改成与 vtanh 相同的顺序。

### 5.2 非一元算子（同一机制的兄弟，实测）

测试设计：gemm/igemm 在 A（输入）与 bias 上分别放 NaN；dwconv/vmulcaddc 在输入上放 NaN；参数取 `(min,max)` = (-1,1)（cfg0）、(-inf,+inf)（cfg1）、(0,6)（cfg2，relu6）。

| 族 | 变体 | 实测 | 注册 |
|---|---|---|---|
| f32-gemm / f32-igemm minmax | `sse*`（`sse`、`sse_load1`、`sse_dup`）| NaN → **output_max**（cfg0 → 1.0，cfg2 → 6.0，cfg1 → +inf）| `gemm-config.c:985-986`（`1x8/4x8__sse_load1`，无 AVX 的 x86）、1739（`4x2c4__sse`）|
| 同上 | `scalar` | NaN → **output_min**（cfg0 → -1.0，cfg2 → 0.0）| `gemm-config.c:698-699`、1084-1085、1622、1807（回退）|
| 同上 | `avx`、`fma3`、`avx512f`、neon、neonfma 全部 | 传播（常量在前 `max(vmin, vacc)`）| — |
| f32-dwconv minmax（含 `_acc2`）| `sse`、`scalar` | cfg0 → -1.0，cfg2 → 0.0，cfg1 → -inf（NaN → output_min）| `dwconv-config.c:318、323`（sse）、169-187（scalar）|
| 同上 | avx、fma3、avx512f、neon | 传播 | — |
| f32-vmulcaddc minmax | `sse`、`scalar` | NaN → output_min（cfg0 → -1.0，cfg2 → 0.0）| `vmulcaddc-config.c:73、77、84` |
| f32-rmax / rmin / rminmax | x86 `sse`、`avx`、`avx512f`、`scalar`；aarch64 `scalar` | **NaN 被静默丢弃**：441 个（批长，位置）组合中保留 17 个（avx、avx512f、scalar；NaN 在最后一个元素的情形），sse 保留 14 个；avx/avx512f/scalar 从长度 2 起，sse 从长度 1 起就有丢弃。机制：`vmax = max(vmax, vt)`（累加器在前）在 x86 上遇到 `vt`=NaN 返回第二个操作数，遇到 `vmax`=NaN 则返回 `vt` | `reduce-config.c:922/927/932/936`（`rmax`：avx512f_u64_acc4、avx_u32_acc4、sse_u16_acc4、scalar_u4_acc4；`rmin`、`rminmax` 同形）|
| 同上 | aarch64 `neon_*` | 441/441 传播 | — |

测试 harness 的取值：`logs/gemm_summary.tsv`、`misc_summary.tsv`、`red_summary.tsv`。

**对 "NaN 变成有限值" 的算子层遮蔽**：`fully-connected-nc.c:659` 与 `convolution-nhwc.c:982` 在输出范围为 (-inf, +inf) 时选用*线性*（无钳位）内核，所以"无激活"的卷积/全连接不会走到 minmax 内核；但只要输出范围有限（relu、relu6、clamp），仍然走 minmax 内核，上表的行为会在真实算子里出现。

### 5.3 读码推断（未实测）

- wasm-x86 风格的 `wasm_f32x4_pmax(vmin, x)`/`pmin(vmax, x)`（常量在前，在 pmax 语义下 NaN 丢给常量）出现在 gemm、igemm、dwconv、dwconv2d-chw、spmm、ppmm、vmulcaddc、conv-hwc2chw、vbinary、rmax/rmin 的 wasmsimd 模板里（`logs/calls_classified.txt`）；推断这些在 wasm-x86 构建上把 NaN 变成钳位常量。我只实测了 wasm 的一元算子（§5.1 的 velu 行）。
- ppmm、spmm、conv-hwc、conv-hwc2chw、dwconv2d-chw 的 sse/scalar 模板同样是变量在前（扫描分类结果），推断与 gemm/dwconv 同样出错，没有逐个跑。
- rdminmax、raddextexp、vscaleextexp、vbinary（max/min 的 sse 版 `_mm_max_ps(a,b)` 取决于调用时的参数顺序）：只做了扫描分类，没有实测。
- HVX 全部：不能运行（见 §3）。
- 样例 `vbinary-microkernel-tester.cc:66/113` 的注释 `TODO: We could check if y[i] is NaN, but not all our kernels do this.` 说明 XNNPACK 维护者知道二元内核里 NaN 行为不一致。

## 6. Task 3：XNNPACK 的 NaN 契约证据

文件均在 `benchmark/XNNPACK`（`867d5a3447`）。

1. **随机测试从不生成 NaN 输入。**
   - `test/vunary-microkernel-tester.h` 随机测试的输入由 `DatatypeGenerator<float>(domain.min, domain.max)` 生成（`src/xnnpack/buffer.h:941-984`）。`domain` 来自 `test/unary-ops.h` 的 `Domain()`，默认是 `Interval::All()`（`[-inf, +inf]`）；在"全范围"分支里生成器取随机比特，`if (std::abs(result) > smallest_normal) return result; else /* Flush denormals (and NaN) to 0. */ return 0`（`buffer.h:973-979`）——**NaN 与非规格数被换成 0**。有限 Domain 则用 `uniform_real_distribution`，当然也没有 NaN。
   - 各 op 的 Domain：Exp `{-10,10}`（`unary-ops.h:570`）、Log `{epsilon, 1000}`（556-558）、ELU `{-20,20}`（217-224）、Sigmoid `{-125,125}`（368-375）、TanH `{-10,10}`（492-499）、GELU/ApproxGELU `{-10,10}`（249、276）、HardSwish `{-4,4}`（300）、Sine/Cosine `{-100,100}`（398、603）、SquareRoot/ReciprocalSquareRoot（fp32）`{eps, max/4}`（451-466、522-537）；其余 op 使用默认 `All()`（NaN 被冲掉成 0）。
   - 算子层与子图层测试同样走 `DatatypeGenerator`：`test/operators/unary-elementwise-nc.cc`、`test/subgraph/unary.cc:109`。

2. **微内核测试里的 NaN 断言是"条件性"的。** `vunary-microkernel-tester.h:122-130`：只有当参考结果 `y_ref` 在 `IsInSupportedRange` 内**且**本身是 NaN 时才断言输出也是 NaN；否则用 `ASSERT_NEAR`。由于输入里没有 NaN、Domain 里也不会让参考函数产生 NaN（SquareRoot 的 Domain 是正数），这条断言对 NaN **输入**是空转。算子层（`unary-elementwise-nc.cc:233-236`）与子图层（`subgraph/unary.cc:161-164`）同形。

3. **`IsInSupportedRange`（"不承诺匹配参考实现"）。** 基类默认 `true`（`unary-ops.h:128-130`）。SquareRoot（468-472）：`return !isnan(y) && !isinf(y)`，注释 `TODO(b/404943039): We have some cases where inf input produces NaN output, that the reference implementation disagrees with.`；ReciprocalSquareRoot（539-543）：`return y != 0.0f`，注释 `TODO(b/404943039): If the input is inf, the result is 0, but we produce NaN.`。这是 XNNPACK 自己承认"边界输入与参考实现不一致、不承诺"的位置，但只涉及 ±inf，没有涉及 NaN。

4. **显式的 NaN 特殊值测试（`special_values`）只有少数 op。**
   - `test/f32-vtanh.cc:41-42`：输入 `{0, -0, 10, -10, +inf, -inf, NaN}` → 输出 `{0, -0, 1, -1, 1, -1, NaN}`，容差 3 ulp。
   - `test/f32-vrsqrt.cc:41-42`：输入 `{+inf, -inf, NaN}` → `{0, NaN, NaN}`。
   - `test/f32-vsqrt.cc:42`：输入 `{0, -0, 1, -1}` → `{0, -0, 1, NaN}`（NaN 是输出，不是输入）。
   - `test/f32-vlog.cc:41-42`：输入 `{1, -1, 0, -0}` → `{0, NaN, -inf, -inf}`（同样没有 NaN 输入）。
   - `f32-vexp.cc:41-42`：`{0, -1e3, 1e3}` → `{1, 0, inf}`（即钳位的目的，没有 NaN）；`f32-vgelu/vapproxgelu/vsin/vcos`：只有有限值。`f32-velu.cc`、`f32-vsigmoid.cc` 没有 `special_values`。
   - 比较函数（`vunary-microkernel-tester.h:232-244`）：期望值非有限时只比较 `fpclassify` 是否相同，所以 NaN 期望值要求输出是 NaN。

5. **算子层不过滤 NaN。** `src/operators/unary-elementwise-nc.c` 没有任何 NaN 检查。全库的 `isnan` 只出现在 `output_min/output_max` 为 NaN 时拒绝创建算子（`fully-connected-nc.c:535-545`、`convolution-nhwc.c:925-936`、`max-pooling-nhwc.c:252-262/310-320`、`subgraph/validation.c:161-170`）。即：**NaN 作为钳位范围被拒绝，NaN 作为数据则原样传给内核。**

6. **文档。** `README.md`、`doc/*.md` 里没有关于 NaN 的描述（grep 无结果）。
7. **网络。** `WebFetch` 对 `github.com/google/XNNPACK/issues/441` 返回模型错误，`curl` 经代理得到 403；`WebSearch` 可用，但只能得到摘要。摘要里列出了 issue #441 `[question] Handling NaN for min/max instruction`（XNNPACK 的 min/max NaN 策略提问），其内容摘要说 "ARM 的 `vminq/vmaxq` 不遵循 IEEE754-2008、SSE2 的遵循"，这与本地实测（NEON 传播 NaN、SSE 返回第二个操作数）不一致，我**不采信摘要的具体论断，只记录该 issue 存在**。另一个搜索结果 jax-ml/jax#41335 称 XNNPACK 的归约在 ≥4096 元素时不传播 NaN，与 §5.2 的归约实测方向一致，但同样是二手摘要。我无法读到 issue 原文，因此无法给出维护者的原话。

**契约结论（逐算子）：**
- **vtanh、vrsqrt（及 vsqrt 的输出为 NaN 的情形）**：测试里显式断言了 NaN 输入/输出行为——vtanh 与 vrsqrt 的 NaN 输入必须得到 NaN。对这两个 op，传播 NaN 是被测试保证的行为。
- **vexp、vlog、velu、vsigmoid、vgelu、vapproxgelu、vsin、vcos、vhswish、vlrelu、vclamp、vrnd 等其余一元算子**：没有测试、文档或 API 说明承诺 NaN 行为；随机测试把 NaN 排除在输入之外。**未规定**。其中 vexp（x86/标量）与 vlog（除 avx512f）把 NaN 变成有限值，velu（wasm-x86/relaxed）对负号 NaN 变成 -1。
- **归约（rmax/rmin/rminmax）、gemm/igemm/dwconv/vmulcaddc 的 sse/scalar minmax**：同样无承诺，维护者在 `vbinary-microkernel-tester.cc` 里有 "not all our kernels do this" 的注释，说明已知存在不一致。
- 总体：**XNNPACK 没有书面承诺 NaN 传播；它确实在同一算子的不同 ISA 实现之间保持 NaN 行为不一致，且不一致的方向与向量/标量、操作数顺序相关。**

## 7. 发现的问题与下一步

### 对 XNN-005 记录的建议（只在此处建议，我没有改 `research/bugs/`）

1. **标题与范围**：把 XNN-005 的范围从"f32-vexp"扩成"变量在前的 x86/标量 max/min 钳位 → NaN 变常量"，影响 f32-vexp（x86 全系列、标量）、f32-gemm/igemm/dwconv/vmulcaddc 的 sse 与 scalar minmax、x86 与标量的 rmax/rmin/rminmax；velu 的 wasm-x86/relaxed 是同类（pmax 语义相反）。f32-vlog 单独立一条（XNN-006 候选）：机制是整数指数提取，不是钳位，且 avx512f 变体恰好不受影响，其他全部受影响，输出 `0x42b1903f`。
2. **注册情况**：在 vexp 里 config 选中的 sse2/sse2fma/avx/fma3/avx512f（div）与标量回退全部受影响；`scalar_exp` 与 `avx512f nr` 不在 config 里。可以直接引用 §3 的注册行。
3. **契约措辞**：建议写成"XNNPACK 对 NaN 输入没有书面契约；vtanh/vrsqrt 有测试断言；vexp 在 x86 与 NEON 之间不一致"，不要写成"违反契约"。**这条需要监督者按 L3 裁定。**
4. **修复建议**：vexp 采用 W19 的交换写法（§4）；gemm 类、dwconv、vmulcaddc 的 sse/scalar 模板需要同样把常量放在前面（`min(vmax, max(vmin, acc))` 在 x86 与标量上传播 NaN）；归约没有简单的交换修复（累加器形式 `max(vmax, vt)` 需要让 NaN 粘住，例如 `max(vt, vmax)` 加上 NaN 在累加器中的检测），建议报给维护者而不是我们给补丁。
5. **新增候选 bug 记录**：XNN-006（vlog NaN → 88.78）、XNN-007（x86/标量 rmax/rmin/rminmax 静默丢 NaN）、XNN-008（gemm/igemm/dwconv/vmulcaddc 的 sse/scalar minmax 钳位把 NaN 变成钳位常量）。我没有自行编号，编号由监督者定。

### 对证明工作的含义

- 凡是把 NaN 放进输入域、观察关系是"数值相等或两边都是 NaN"的 kernel（vexp、vlog、gemm/dwconv 的 sse/scalar、x86 归约），原版必然给出反例，应按 L1 处理：先看 XNNPACK 接受该输入（API 不拒绝；算子层不过滤；§6 第 5 点），再看参考语义；补充"输入不含 NaN"这种条件必须写成 `/* [VEKTO-C-候选] */` 交监督者审核，原始不等价结论保留。
- 对 vtanh 这类带 NaN 断言的 op，NaN 在输入域内。
- 对 vexp 若采用 W19 的修复，则"原版 vs 修复版"的差异恰好只有 NaN；差分哈希（§4）给出了这一点的测试证据（不是证明）。

### 局限

- HVX：全部未实测；wasm 仅限一元算子；relaxed-simd 的 `relaxed_max/min` 行为是"实现定义"，node/V8 只给出一个样本。
- 差分哈希：aarch64 是抽样；QEMU 对 NEON 的 NaN 规则是否与真机完全一致没有核对（NEON `vmaxq_f32` 传播 NaN 是架构规定，不是 QEMU 的偶然）。
- 扫描的 738 个调用点里，有一批只做了"读码分类"，见 §5.3。
- 没有做 qs8/qu8-vcvt 的实测（§1 说明）。

## 8. 清理

后台任务全部结束（最后一个 `run_fix_all.sh` 以 rc=0 退出，`logs/run_fix_all.done` 存在）。本沙箱每次调用的 PID 命名空间不同，`ps`/`pgrep` 看不到其他调用启动的进程，所以无法用 `pgrep` 直接确认；改以文件时间戳和 Bash 任务状态判断：上一次会话遗留的 `run_fix_all.sh`（beeeprwxm）经 TaskStop 停止，随后静置 5 分钟以上确认 `logs/hash`、`harness/obj` 不再变化，再清理重跑；`harness/obj/hash-*` 下没有残留 `.exe`。
