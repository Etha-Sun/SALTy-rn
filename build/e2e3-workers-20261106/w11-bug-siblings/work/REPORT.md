# W11 报告：XNN-003 / XNN-004 兄弟 kernel 排查

## 结论
**完成。** XNN-003 的同款缺陷（RVV 尾部不可知累加）在 s8/u8 全部 6 个 RVV kernel 与 f16 的 6 个 RVV kernel 上都得到最小反例，其中 9 个在 `reduce-config.c` 里是 RISC-V 上的实际选中项；f32 的 12 个 RVV kernel 用了 `_tu`，不受影响。XNN-004 的 UB 只影响 s8 的 `rmax` 与 `rminmax`（max 路径）；s8 `rmin`、全部 u8 HVX kernel 不受影响。修复建议都已在 QEMU / UBSan 上复测通过。另外发现一个范围外的同类问题：RVV 求和 kernel（rsum 系列）也有相同模式，见 §4。

**第 2 轮（RVV 全库扫描）：完成。** 脚本筛查 479 个 `*rvv*.c`（`gen/` 与 `*.c.in`），人工逐类排除后，整个库里受 XNN-003 模式影响的是 **8 个模板 / 26 个生成文件 / 15 个注册项**：第 1 轮的 12 个文件（2 个模板）加上新确认的 **14 个求和类文件（6 个模板，其中 6 个注册）**。14 个新文件在 `ta_all_1s=true` 下都有最小反例（VLMAX+1 个全 1，期望 n，得 NaN 或错整数），`ta_all_1s=false` 下 0 不一致；每个模板给了 `_tu` 修复，14 个修复版在 VLEN 128/256/512 × `ta_all_1s` 两种设置下 0/1152 不一致。详见 §6。没有发现别的 RVV 家族；rdsum、rdminmax、dwconv2d-chw 等经读源码排除（§6.2）。

范围：只做源码分析 + 可复现反例，没有 QCP 证明，没有修改 `benchmark/XNNPACK` 或 `research/bugs/`。所有被测文件都是原版（sha256 见 `logs/sha256-originals.txt`；XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`，工作树干净）。

## 1. XNN-003 兄弟：RVV 逐文件表

机理：首块 `vl1 = vsetvl(batch)` 把 `vl1` 个 lane 装入累加器；后续块 `vl < vl1` 时用不带 `_tu` 的 `vmax/vmin/vfmax/vfmin`（tail-agnostic），尾部 lane `[vl, vl1)` 可被写成全 1。最后对 `vl1`（f16/f32 是 `N`）个 lane 归约。
RVV 1.0 允许尾部保持不变，也允许写全 1，QEMU 默认保持不变，所以默认设置下看不到。

**重要补充（对 XNN-003 记录的修正）：** 尾部写全 1 不只是"加入一个垃圾值"，它**覆盖了累加器里已累计的 lane**，所以 u8 `rmin`（全 1 = 255，对 min 看似无害）同样出错：被覆盖的 lane 里的真实最小值丢失。f16 同理：全 1 是 NaN，被 `vfredmin/vfredmax` 忽略，对应 lane 的真值丢失。

| 文件 | 受影响 | 证据（QEMU，`rvv_ta_all_1s=true` 的不一致数 / 用例数，VLEN 128/256/512） | 最小反例（VLEN=128，batch=VLMAX+1） | 注册行 `src/configs/reduce-config.c` |
|---|---|---|---|---|
| `s8-rminmax/gen/s8-rmax-rvv-u8v.c`（XNN-003 原例） | 是 | 440 / 452 / 437 of 2250 | 129 字节全 -128，output[0]=-128：期望 -128，得 -1 | :144 `s8_rmax` |
| `s8-rmin-rvv-u8v.c` | 是 | 792 / 812 / 788 of 2250 | 129 字节全 0，output[0]=127：期望 0，得 -1 | :256 `s8_rmin` |
| `s8-rminmax-rvv-u8v.c` | 是 | 1103 / 1072 / 1059 of 2250 | 全 0，out={127,-128}：min 期望 0 得 -1；全 -128：max 期望 -128 得 -1 | :199 `s8_rminmax` |
| `u8-rmax-rvv-u8v.c` | 是 | 644 / 586 / 570 of 2250 | 全 0，output[0]=0：期望 0，得 255 | :323 `u8_rmax` |
| `u8-rmin-rvv-u8v.c` | 是（丢 lane，不是垃圾值） | 601 / 570 / 590 of 2250 | in[1]=0，其余 255，output[0]=255：期望 0，得 255 | :427 `u8_rmin` |
| `u8-rminmax-rvv-u8v.c` | 是 | 1214 / 1164 / 1184 of 2250 | 全 0，out={255,0}：max 期望 0 得 255；in[1]=0 其余 255：min 期望 0 得 255 | :375 `u8_rminmax` |
| `f16-rmax-rvvfp16arith-u8v.c` | 是 | 311 / 328 / 334 of 2430 | n=65 个 f16，in[2]=100，其余 0，init -inf：期望 100，得 0 | :783 `f16_rmax` |
| `f16-rmin-rvvfp16arith-u8v.c` | 是 | 629 / 635 / 646 of 2430 | in[1]=-100，其余 0，init +inf：期望 -100，得 0 | :881 `f16_rmin` |
| `f16-rminmax-rvvfp16arith-u8v.c` | 是 | 779 / 775 / 756 of 2430 | 同上：期望 (-100,100)，得 (0,0) | :833 `f16_rminmax` |
| `f16-rmax/rmin/rminmax-rvvfp16arith-u4v.c`（3 个） | 是 | 309–328 / 616–635 / 775–779 of 2430 | 同上，n = VLEN/4+1 | 未注册（只注册 u8v） |
| `f32-rmax/rmin/rminmax-rvv-u{1,2,4,8}v.c`（12 个） | **否** | 三个 VLEN 下 `ta_all_1s=true` 全部 0 / 2430 | — | :967 / :1100 / :1026（u8v） |

所有"受影响"项在 `rvv_ta_all_1s=false` 下都是 0 不一致（原版在 QEMU 默认设置下通过，XNNPACK 自己的测试因此暴露不了）。
f32 模板用 `__riscv_vfmin_vv_f32m*_tu` / `vfmax_..._tu`，所以免疫；f16 模板（SiFive，`src/f16-rminmax/rvv.c.in`）是从 f32 模板改的，却没带上 `_tu`。f32/f16 的 `N` 个 lane 归约、首块 `vmv_v_v` 都没有问题。

注册条件：s8/u8 在 `XNN_ARCH_RISCV && XNN_ENABLE_RISCV_VECTOR` 且 `arch_flags & xnn_arch_riscv_vector`；f16 在 `XNN_ENABLE_RISCV_FP16_VECTOR` 且 `xnn_arch_riscv_vector_fp16_arith`。`batch` 是任意正字节数，没有排除 VLMAX+r 形式，触发条件是合法输入。**哪些真实芯片把 tail 写成全 1：未知**（见"限制"）。

设置：RVV 1.0（`vext_spec=v1.0`），VLEN 128/256/512 各测 s8/u8 2250 个、f16/f32 2430 个用例（batch ∈ {1, 7, VLMAX−1, VLMAX, 2·VLMAX, VLMAX+{1,2,3,7,VLMAX/2,VLMAX−1}, 2·VLMAX+同上, 3·VLMAX+5}；常数填充和随机填充；init 取极端值与随机值），参考是标量 min/max（初值为 output 原值）。s8/u8 用 QEMU 7.2，f16 和 f32 用 QEMU 11.1.3（需要 Zvfh）。f16/f32 数据不含 NaN。

### 修复建议（与 V-006 同款）
把合并改为尾部不变的 `_tu` 版本：
- s8/u8 模板 `src/s8-rminmax/rvv.c.in`（u8 也由它生成）：`vmin = __riscv_vmin_vv_i8m8_tu(vmin, vmin, vinput, vl)`，`vmax = __riscv_vmax_vv_i8m8_tu(vmax, vmax, vinput, vl)`；u8 用 `vminu/vmaxu_vv_u8m8_tu`。
- f16 模板 `src/f16-rminmax/rvv.c.in`：`t0 = __riscv_vfmin_vv_f16m${LMUL}_tu(t0, t0, vec, vl)`，`t1 = __riscv_vfmax_vv_f16m${LMUL}_tu(t1, t1, vec, vl)`。

`variants/*.patch`（12 个，每个 generated 文件一个，对 `src/` 相对路径）是这一改动对已生成文件的补丁；`variants/*.c` 是应用后的文件。它们由 `rvv/make_fixed.sh` 里的 sed 生成，是修复提案，**不是证明包的一部分**。修复版跑同一套差分测试：12 个文件在 `ta_all_1s` 两种设置、三个 VLEN 下都是 0 不一致（`logs/fixed-summary.md`）。性能未实测。

## 2. XNN-004 兄弟：HVX 逐文件表

`src/xnnpack/simd/s8-hvx.h` 的两个 reduce helper 都返回 `float`，但读法不同：
- `xnn_reduce_max_s8`（:39–48）：`return *((uint8_t*)&v);`，读成无符号字节（0..255）。负的最大值变成 128..255，赋给 `int8_t` 时越界，UB。
- `xnn_reduce_min_s8`（:50–59）：`return *((int8_t*)&v);`，读成有符号字节（-128..127），转 `int8_t` 总在范围内，无 UB。XNN-004 记录里"`xnn_reduce_min_s8` 结构相同"这句不准确，应改。
- `src/xnnpack/simd/u8-hvx.h` 的 `xnn_reduce_{max,min}_u8` 返回 float 的 0..255，转 `uint8_t` 总在范围内，无 UB。`f32-hvx.h` 的 reduce 返回的就是 float，不涉及整数转换。

| 文件 | 受影响 | 证据 | 注册行 |
|---|---|---|---|
| `s8-rminmax/gen/s8-rmax-hvx-u256-acc2.c` | **是**（max 路径） | UBSan -O0 abort；O2 + `-fsanitize=float-cast-overflow -fsanitize-trap` 同样 trap（`logs/hvx-matrix.log`） | :136 `s8_rmax`（`XNN_ARCH_HEXAGON && XNN_ENABLE_HVX` 且 `xnn_arch_hvx`） |
| `s8-rminmax/gen/s8-rminmax-hvx-u256-acc2.c` | **是**（max 路径；min 路径无问题） | 同上 | :193 `s8_rminmax` |
| `s8-rminmax/gen/s8-rmin-hvx-u256-acc2.c` | 否 | 6 种数据 × 14 个长度全部不 abort | :248 `s8_rmin` |
| `u8-rminmax/gen/u8-rmax/rmin/rminmax-hvx-u256-acc2.c` | 否 | 同上，不 abort、结果正确 | :316 / :419 / :369 |

触发条件比 XNN-004 记录的更宽（实测，`logs/hvx-cex-min.log`）：不是"输入的最大值为负"，而是**向量累加器的最大值为负**。累加器初值是 `splat(output[0])`，所以：
- `rmax`，batch=1，input={0}，output[0]=-128：UBSan 报 `128 is outside the range ... signed char`。batch 不足 128 时向量部分只有 init 的 splat，init 为负就触发，与 input 无关。
- `rmax`，batch=128，input 全 -5，output[0]=-128：UBSan 报 `251 ...`。
- `rminmax`，batch=128，input 全 -5，out={127,-128}：同上，`251`。
- 对照：`rmin` 同样输入不触发。

值本身：关闭 UBSan 的 -O0 与 -O2 得到的数值都正确（`cexh_nosan` / `cexh_O2`），所以目前不会出错，依赖的是未定义行为的回绕实现。`logs/hvx-run.log` 里 zig 默认 UBSan 的 -O0 构建在 `s8_rmax` 第一个用例就 abort。

### 修复建议（V-007 同款）
`s8-hvx.h:47`：`return *((uint8_t*)&v);` → `return *((int8_t*)&v);`（与 `xnn_reduce_min_s8` 一致）。一行，值域落在 -128..127，转换总在范围内。更干净的做法是把返回类型改成 `int8_t`。复测：打补丁后的头文件（`variants/s8-hvx.h.patch`，overlay 在 `variants/hvx-overlay/`），6 个 HVX kernel × 6 种数据 × 14 个长度，UBSan -O0 全部通过且 0 不一致（`logs/hvx-fixed.log`）。

## 3. 建议的 bug 记录更新（监督者合并；我没有改 `research/bugs/`）

**XNN-003（扩展或拆分）**
- 受影响范围由 "s8-rmax（及推断的另外 5 个）" 改为 **已逐个确认**：s8 rmax/rmin/rminmax、u8 rmax/rmin/rminmax（全部 `rvv_u8v`，注册行 :144 :256 :199 :323 :427 :375）。
- 新增 f16：`f16-r{max,min,minmax}-rvvfp16arith-u{4,8}v`，注册的是 u8v 三个（:783 :881 :833）。这是另一个模板（`src/f16-rminmax/rvv.c.in`，SiFive）。建议单独成条（如 XNN-003b）或在同条下列为第二个文件族。
- f32 `f32-rminmax/rvv.c.in` 已用 `_tu`，无问题；这是修复的现成参照。
- 机理描述改为"尾部写全 1 覆盖已累计的 lane"（u8 rmin / f16 的 NaN 被忽略都是丢 lane，不是垃圾值入选）。
- 修复补丁清单与验证见 §1；性能仍未实测。
- 对外报告仍需用户同意，这里不报告。

**XNN-004（缩小范围、放宽触发条件）**
- 受影响：只有 `xnn_reduce_max_s8`，即 `s8-rmax-hvx-u256-acc2` 与 `s8-rminmax-hvx-u256-acc2` 的 max 输出。`s8-rmin-hvx` 不受影响（`reduce_min_s8` 读的是 `int8_t`）。u8 HVX 三个都不受影响。
- 触发条件：向量累加器最大值（含 `splat(output[0])` 的 init）为负，batch=1、output[0]=-128 也触发。
- 现象：不是函数返回错误值，是 UB；当前编译产物数值正确（-O0 无 UBSan、-O2 均正确）。
- 修复：`s8-hvx.h:47` 读成 `int8_t`，已复测。

**新条目候选（范围外，见 §4）：RVV 求和类 kernel 的同样模式。**

## 4. 范围外的同类发现（第 1 轮的快速核对；第 2 轮已逐个做实，以 §6 为准）
`rvv/harness_sum.c` 在 n = VLMAX+1、全 1 输入、output 初值 0、scale=1 时，QEMU 11.1.3 `rvv_ta_all_1s=true`（`logs/rvv-sum-side.log`）：
- `f32_rsum_u4v`、`f32_rsum2_u4v`、`f16_f32acc_rsum_u4v`、`f16_f32acc_rsum2_u4v`：结果为 NaN（期望 n）。
- `qs8_rsum_u2v`：VLEN=128 得 -29（期望 33）；VLEN=256 得 -61；VLEN=512 得 -125。`qu8_rsum_u2v`：得 4294967267 等。
- `ta_all_1s=false` 下全部正确。
- 源码上的原因相同：`vfadd` / `vfmacc` / `vfwmacc` / `vwadd_wv` 都不带 `_tu`，累加器的尾部 lane 被写全 1，随后对 `vlmax` 个 lane 做归约。
- 这六个都是 `reduce-config.c` 的注册行（:552 :619 :676 :730 :1187 :1265）。其他 LMUL 变体（f32-rsum u1v/u2v/u8v、f16-f32acc u2v、qs8/qu8 u1v 等）用同一模板，未逐个跑。
- **没有给修复补丁，也没有逐文件确认**；这只是对注册项的单点检查（一个输入形状）。建议用同一套 harness 做一次 RVV 全库扫描：搜索所有"部分 vl 迭代累加到 vlmax 寄存器、再对 vlmax 归约"的 kernel（rdsum、rdmax、vunary 等没看）。

## 5. 限制与注意
- 只在 QEMU 上验证。"写全 1"是 RVV 1.0 允许的实现行为，不是 QEMU 的缺陷；真实芯片上是否发生未知。
- 项目的 vsetvl 模型把尾部当"任意值"；RVV 1.0 规范只允许"保持原值"或"全 1"，本测试用的是后者。
- 没有探讨 `VLMAX < AVL < 2·VLMAX` 时 vsetvl 允许返回更小的 `vl`：这些 kernel 把首块 `vl1` 作为后面归约的长度，在这种情形下前后一致（后续 `vl ≤ vl1`），不额外引入问题，但没有在实现上实测。
- f16/f32 测试没有 NaN 输入，NaN 语义（vfmin/vfmax 忽略 NaN，与标量参考是否一致）没有展开，不影响本报告结论。
- HVX 只测了 qemu-hexagon 7.2（`-cpu v67`，`hvxv68+hvx_length128b`，与 W03 一致）；O2 下的 float-cast-overflow trap 在 QEMU 里表现为段错误（rc=139），是 trap 指令，不是内存错误。
- 没有做"可选"项：用修复版复用 W04 的证明包验证修复（有余力再做）。没有做，理由是任务以反例为主，且 NEON 侧仍受阻于 R23。

## 6. 第 2 轮：RVV 全库扫描

### 6.1 扫描方法（`scan/scan_rvv.py`，输出 `scan/*.tsv`、`logs/scan-*.txt`）
对象：`benchmark/XNNPACK/src/**` 下文件名含 `rvv` 的 `.c`（含 `gen/`）和 `.c.in`，共 479 个文件。四道筛查：
1. **selfref**：存在 `X = __riscv_v*(… X …)` 形式的自引用赋值（不带 `_tu`/`_tum`/`_mu` 等策略后缀）。
2. **selfref+vlvar**：同时该文件里 `vsetvl` 出现在循环里（vl 随迭代变化）。
3. **loop-carried**：`X` 在循环外声明，在含 `vsetvl` 的循环里被非策略 op 重新赋值（即 vl 可变的循环携带累加器）。结果只有 **26 个文件**，全部落在 8 个模板（`logs/scan-carried-summary.txt`）。
4. **straight-line**：非循环的、第一次赋值之后 vl 又被改变的情形（`logs/scan-straight-summary.txt`）：只命中 `f32-dwconv2d-chw`（16 个）。
另外 `scan-any`（任意循环外声明变量被赋值）多出 `f32-rminmax`（12）、`f32-raddstoreexpminusmax`（2）、`f32-dwconv2d-chw`（16），逐个看了源码。

### 6.2 排除与确认（人工）
| 家族 | 结论 | 理由 |
|---|---|---|
| s8/u8-rminmax（6）、f16-rminmax（6） | **受影响** | 第 1 轮 |
| f32-rsum（4）、f32-rsum2（2）、f16-f32acc-rsum（2）、f16-f32acc-rsum2（2）、qs8-rsum（2）、qu8-rsum（2） | **受影响（新）** | 首块 `vlmax=vsetvl(batch)` 后累加器 vlmax 个 lane，循环里最后一块 `vl<vlmax` 用非 `_tu` 的 `vfadd/vfmacc/vfwadd_wv/vfwmacc/vwadd_wv/vwaddu_wv`，随后 `vred*(…, vlmax)`（f32-rsum 首块直接 `vle32(input, vlmax)`） |
| f32-rminmax（12） | 免疫 | 每个累加更新都是 `_tu` |
| f32-raddstoreexpminusmax（2） | 免疫 | `vsum = vfadd_vv_f32m4_tu(vsum, vsum, …)` |
| f32/f16/qs8/qu8/s8/u8 rdsum、rdsum2、rdminmax | 免疫 | 累加器在每个列块 `n=vsetvl(channels)` 之后创建，内层累加、乘 scale、写回全部用同一个 `n`，不会跨 vl 变化 |
| f32-dwconv2d-chw（16，straight-line 误报） | 免疫 | 读源码：重设 vl 之前向量已死 |
| gemm/igemm/dwconv/spmm/maxpool/vbinary/vclamp/vunary/vcvt/vrnd 等 | 免疫 | 累加器的 vl 在其整个生命期固定，或每次迭代重新定义，或是全 lane 同值的 splat 常量（如 argmaxpool 的 `fidx_f32v`、vrsqrt 常量）；因为 vsetvl 保证后续 `vl ≤ vl1`，splat 在尾部被改写也不改变有效 lane |
| x32-packw、x32-transposec | 免疫 | 不含自引用累加 |

### 6.3 新确认的 14 个求和类 kernel
差分矩阵：每个 kernel 1152 个用例（长度 {1, 7, VLMAX−1, VLMAX, 2·VLMAX, VLMAX+{1,2,3,7,VLMAX/2,VLMAX−1}, 2·VLMAX+同上, 3·VLMAX+5} × 数据模式 × 初值；浮点数据取小整数，使求和精确；参考是标量求和），QEMU 11.1.3，VLEN 128/256/512。
结果：`ta_all_1s=false` 全部 0/1152；`ta_all_1s=true` 的不一致数（VLEN 128 / 256 / 512，of 1152）：

| 文件 | 不一致数 | 最小反例（n=VLMAX+1，全 1，init 0，scale 1；期望 n；VLEN 128/256/512） | 注册行 | 算子可达 |
|---|---|---|---|---|
| f32-rsum-rvv-u1v | 896 / 832 / 832 | NaN（n=5/9/17） | 否 | — |
| f32-rsum-rvv-u2v | 832 / 832 / 832 | NaN（n=9/17/33） | 否 | — |
| **f32-rsum-rvv-u4v** | 832 / 832 / 832 | NaN（n=17/33/65） | :1187 | sum_nd、mean_nd（fp32） |
| f32-rsum-rvv-u8v | 832 / 832 / 832 | NaN（n=33/65/129） | 否 | — |
| **f32-rsum2-rvv-u4v** | 832 / 832 / 832 | NaN（n=17/33/65） | :1265 | sum_squared_nd、mean_squared_nd（fp32） |
| f32-rsum2-rvv-u8v | 832 / 832 / 832 | NaN（n=33/65/129） | 否 | — |
| f16-f32acc-rsum-rvvfp16arith-u2v | 832 / 832 / 832 | NaN（n=17/33/65） | 否 | — |
| **f16-f32acc-rsum-rvvfp16arith-u4v** | 832 / 832 / 832 | NaN（n=33/65/129） | :676 | sum_nd、mean_nd（fp16） |
| f16-f32acc-rsum2-rvvfp16arith-u2v | 832 / 832 / 832 | NaN（n=17/33/65） | 否 | — |
| **f16-f32acc-rsum2-rvvfp16arith-u4v** | 832 / 832 / 832 | NaN（n=33/65/129） | :730 | sum_squared_nd、mean_squared_nd（fp16） |
| qs8-rsum-rvv-u1v | 798 / 793 / 800 | -13 / -29 / -61（n=17/33/65） | 否 | — |
| **qs8-rsum-rvv-u2v** | 793 / 800 / 792 | -29 / -61 / -125（n=33/65/129） | :552 | sum_nd/mean_nd（qint8）；convert_nc_f16/f32→qd8 的行和 |
| qu8-rsum-rvv-u1v | 832 / 832 / 832 | 4294967283 / …267 / …235 | 否 | — |
| **qu8-rsum-rvv-u2v** | 832 / 832 / 832 | 4294967267 / …235 / …171 | :619 | sum_nd/mean_nd（quint8）；convert_nc_f16/f32→qdu8 的行和 |

（原始日志：`logs/sum-<kernel>.log`、`logs/sum-summary.md`；最小反例：`logs/rvv-cex-min-sum.log`，84 行 = 14 kernel × 3 VLEN × 2 种 `ta_all_1s`，其中 `false` 42 行全 OK，`true` 42 行全 MISMATCH。）

**注册条件：** qs8/qu8 在 `XNN_ARCH_RISCV && XNN_ENABLE_RISCV_VECTOR`（:549、:616 起，无附加 arch_flags 判断）；f32 在同一宏（:1184、:1262）；f16 在 `XNN_ENABLE_RISCV_FP16_VECTOR` 且 `xnn_arch_riscv_vector_fp16_arith`（:672–675、:726–729）。注册的只有 u2v（qs8/qu8）和 u4v（f32/f16）六个，其余 8 个只能由测试/bench 直接引用。

**算子可达性：** `src/operators/reduce-nd.c:450–541` 按数据类型和算子类型选择 config：fp16 sum/mean → `f16_f32acc_rsum`，sum_squared/mean_squared → `f16_f32acc_rsum2`；fp32 同理 → `f32_rsum` / `f32_rsum2`；qint8 sum/mean → `qs8_rsum`；quint8 → `qu8_rsum`。`src/operators/unary-elementwise-nc.c:843–870` 的 f16/f32→qd8/qdu8 convert 用 `qs8_rsum`/`qu8_rsum` 算行和。reduce-nd 对每一行以"被归约的最内维 × 元素字节数"作为 `batch` 调用 ukernel；convert 以 channels 作为 batch。所以最内归约维大小为 VLMAX+r（例如 VLEN=128 时 fp32 u4v：17 个元素）的合法输入就触发，不需要特殊形状。上游 rminmax 家族的算子可达性（第 1 轮外补充）：qu8 softmax 用 `u8_rmax`，f16 softmax 用 `f16_rmax`，f16→qd8 convert 用 `f16_rminmax`，reduce-nd 的 max/min 用 `{s8,u8,f16,f32}_{rmax,rmin}`；`s8_rminmax` 与 `u8_rminmax` 已注册但 `src/` 里没有任何算子引用（只有 config 本身）。
**触发前提不变：** 只有实现把 tail-agnostic 的尾部写成全 1 才出错，真实芯片是否如此未知；QEMU 默认不触发。

### 6.4 `_tu` 修复提案（每模板一条，`variants/`）
`rvv/make_fixed_sum.sh` 对 14 个生成文件各做一条 sed（共改 28 行），产物 `variants/<name>.c` 与 `variants/<name>.c.patch`；对应的模板修改（`*.c.in`）：

| 模板 | 改动 |
|---|---|
| `f32-rsum/rvv.c.in` | `vsum = __riscv_vfadd_vv_f32m${LMUL}(vsum, vinput, vl)` → `__riscv_vfadd_vv_f32m${LMUL}_tu(vsum, vsum, vinput, vl)` |
| `f32-rsum2/rvv.c.in` | `__riscv_vfmacc(vsum2, vinput, vinput, vl)` → `__riscv_vfmacc_tu(vsum2, vinput, vinput, vl)` |
| `f16-f32acc-rsum/rvv.c.in` | `__riscv_vfwadd_wv(vsum, vinput, vl)` → `__riscv_vfwadd_wv_tu(vsum, vsum, vinput, vl)` |
| `f16-f32acc-rsum2/rvv.c.in` | `__riscv_vfwmacc(vsum2, vinput, vinput, vl)` → `__riscv_vfwmacc_tu(vsum2, vinput, vinput, vl)` |
| `qs8-rsum/rvv.c.in` | `__riscv_vwadd_wv_i32m${LMUL}(vsum, vinput16, vl)` → `…_tu(vsum, vsum, vinput16, vl)` |
| `qu8-rsum/rvv.c.in` | `__riscv_vwaddu_wv_u32m${LMUL}(vsum, vinput16, vl)` → `…_tu(vsum, vsum, vinput16, vl)` |
| `s8-rminmax/rvv.c.in`、`f16-rminmax/rvv.c.in` | 见 §1 修复建议 |

复测（`rvv/run_all_sum_fixed.sh`，同一 harness）：14 个修复版在 VLEN 128/256/512 × `ta_all_1s={false,true}` 下均为 0/1152（`logs/fixed-sum-summary.md`）。首块的 `vle32(input, vlmax)`（f32-rsum）与零初始化不受影响。性能未测：`_tu` 只是改变尾部策略，通常不增加指令，但在部分实现上可能影响寄存器重命名，未量化。

### 6.5 模板 → 受影响文件 → 注册数

| 模板 | 受影响生成文件 | 注册项（`reduce-config.c`） | 已有 `_tu` 的对照 |
|---|---|---|---|
| `s8-rminmax/rvv.c.in`（S8 与 U8 两个 DATATYPE） | 6（s8/u8 × rmax/rmin/rminmax，u8v） | 6（:144 :199 :256 :323 :375 :427） | `f32-rminmax/rvv.c.in` |
| `f16-rminmax/rvv.c.in` | 6（u4v、u8v × 3） | 3（u8v，:783 :833 :881） | 同上 |
| `f32-rsum/rvv.c.in` | 4（u1v–u8v） | 1（u4v，:1187） | |
| `f32-rsum2/rvv.c.in` | 2（u4v、u8v） | 1（u4v，:1265） | |
| `f16-f32acc-rsum/rvv.c.in` | 2 | 1（u4v，:676） | |
| `f16-f32acc-rsum2/rvv.c.in` | 2 | 1（u4v，:730） | |
| `qs8-rsum/rvv.c.in` | 2 | 1（u2v，:552） | |
| `qu8-rsum/rvv.c.in` | 2 | 1（u2v，:619） | |
| **合计 8 个模板** | **26** | **15** | |

### 6.6 建议的 bug 记录结构（供监督者决定；我没有改 `research/bugs/`）
推荐**把 XNN-003 升为"家族"**，一个根因条目 + 按模板分的子项，因为根因、修复方式（给累加更新加 `_tu`）、触发条件（`ta_all_1s` 且 batch 不是 VLMAX 的整数倍）完全相同：
- **XNN-003 家族（根因）**：RVV 循环携带累加器用 tail-agnostic 的 op 更新，最后一块 `vl` 变小时尾部 lane（含已累计的值）可被写成全 1，随后 `vred*` 读全部 vlmax/vl1 个 lane。
- **子项 a — rminmax（s8/u8/f16）**：3 个模板层面的 bug：`s8-rminmax/rvv.c.in`（覆盖 s8 与 u8，12 个 gen 中的 6 个）、`f16-rminmax/rvv.c.in`（6 个 gen）。其中 u8-rmin、f16 是"丢 lane"而不是"垃圾值入选"。
- **子项 b — rsum（f32/f16/qs8/qu8）**：6 个模板，14 个 gen，6 个注册。表现是 NaN（浮点）或错整数（量化）；其中 f32/f16 的结果直接变成 NaN，比 min/max 类更容易被发现，建议优先级更高。
- 若要拆分：按"算子可达路径"拆 rminmax（softmax / reduce max,min / convert）与 rsum（sum,mean / convert 行和）也可行，但根因条目应保持一个，避免重复的补丁说明。
- 每个子项记录：模板、受影响 gen 文件、注册行、算子可达路径、最小反例（`logs/rvv-cex-min-*.log`）、补丁（`variants/*.patch`）。
- XNN-004（HVX）保持独立，不属于这个家族。

### 6.7 第 2 轮限制
- 全部在 QEMU 上；"尾部写全 1"是 RVV 1.0 允许的行为，不是 QEMU 缺陷，真实芯片未知。
- 扫描是文本级的：只识别 `X = __riscv_v…(… X …)` 形式；通过别名、宏或 helper 函数更新累加器的 kernel 会漏掉（扫描范围内 `gen/` 的 f32-raddstoreexpminusmax 里 helper 只做逐元素运算，已看过）。
- 对 f16 求和只测了 NaN-free 的小整数数据。
- 没有检查 `s8_rminmax` / `u8_rminmax` 在测试/bench 里是否被引用（只确认了 `src/` 里的算子不用）。
- 可选项（用 W04 证明包证明修复后 u8-rmin ≡ NEON u8-rmin）**没有做**：W04 的包是 s8-rmax，NEON 侧在第 1 轮就受阻于 R23，且 u8-rmin 需要新的证明包，建议单独立项。

## 命令、路径、日志
工作目录 `work/`（本目录）。每条命令的退出码为 0（脚本本身）；差分测试的不一致数见日志，不一致时 harness 返回非 0，我用日志而不是退出码判断。

```
rvv/run_all_int.sh      # s8/u8 六个 kernel，QEMU 7.2，ta_all_1s=false/true，VLEN 128/256/512 -> logs/rvv-xnn_*.log
rvv/run_all_fp.sh       # f16 u4v/u8v 与 f32 u1v..u8v 共 18 个，QEMU 11.1.3 -> logs/rvv-xnn_*.log
rvv/summarize.py        # -> logs/rvv-summary.md ; rvv/summarize.py fixed -> logs/fixed-summary.md
rvv/run_cex_min.sh      # s8/u8 最小反例 -> logs/rvv-cex-min-int.log
rvv/run_cex_min_f16.sh  # f16 最小反例   -> logs/rvv-cex-min-f16.log
rvv/make_fixed.sh && rvv/run_all_fixed.sh   # 修复提案与复测 -> variants/, logs/fixed-*.log
rvv/run_sum_side.sh     # §4 范围外核对 -> logs/rvv-sum-side.log
python3 scan/scan_rvv.py                       # 第 2 轮扫描 -> scan/*.tsv, logs/scan-*.txt（rc=0）
scan/skeleton.sh <src-rel-path>...             # 打印 kernel 的 vl/循环/累加骨架（人工核对用）
rvv/run_all_sum.sh                             # 14 个求和 kernel 矩阵，QEMU 11.1.3 -> logs/sum-xnn_*.log；rvv/summarize.py sum -> logs/sum-summary.md（rc=0）
rvv/run_cex_sum_main.sh                        # 求和最小反例 -> logs/rvv-cex-min-sum.log（脚本 rc=1，因为 harness 在 MISMATCH 时返回非 0；42 MISMATCH 全在 ta_all_1s=true，42 OK 全在 false）
rvv/make_fixed_sum.sh && rvv/run_all_sum_fixed.sh   # 求和 _tu 修复 -> variants/, logs/fixed-sum-*.log；rvv/summarize.py fixed-sum -> logs/fixed-sum-summary.md（rc=0，14×0 不一致）
hvx/run_hvx.sh          # logs/hvx-run.log
hvx/run_hvx_matrix.sh   # 6 kernel x 6 数据 x {O0 UBSan, O2 trap} -> logs/hvx-matrix.log
hvx/run_cex_hvx_min.sh  # HVX 最小输入 -> logs/hvx-cex-min.log
hvx/run_hvx_fixed.sh    # 修复提案复测 -> logs/hvx-fixed.log
```
原版文件 sha256：`logs/sha256-originals.txt`（第 1 轮），`logs/sha256-originals-sum.txt`（第 2 轮 14 个求和文件）；`git -C benchmark/XNNPACK status --porcelain` 为空（2 轮结束时都核对过）。构建的二进制在 `rvv/bin*/`、`hvx/bin/`（可删）。

## 修改清单
- 没有规则工具输出、没有新增条件、没有新 shim（本任务不产出证明包）。
- 新增的只有：harness（`rvv/harness_*.c`、`hvx/harness_hvx.c`）、复现脚本、扫描脚本（`scan/`）、修复提案（`variants/`）、日志。第 2 轮新增 `rvv/harness_sum2.c`、`rvv/cex_min_sum.c`、`rvv/run_*sum*.sh`、`rvv/make_fixed_sum.sh`、`scan/scan_rvv.py`、`scan/skeleton.sh`，以及 `variants/` 下 14 个求和修复文件和补丁。
- 第 2 轮没有失败重试；只有一次 Bash 工具对复合命令的拒绝，改为脚本包装后重跑。
- 重试：无失败重试。有两处过程调整：HVX 第一版 harness 在 O0 UBSan 下首个用例 abort，改成按 (kernel, 数据模式) 逐个运行；`-fsanitize=float-cast-overflow` 在 -O2 下链接失败（缺运行时），改用 `-fsanitize-trap`。

## 发现的问题与下一步
1. XNN-003 扩到 12 个文件、两个模板（见 §3）。需要监督者合并记录；修复补丁已给。
2. XNN-004 缩小范围到 `reduce_max_s8`，触发条件放宽（见 §3）。
3. RVV 求和类 kernel 有同样模式（§4，第 2 轮 §6 已做实并扫描全库）：XNN-003 建议升为家族（§6.6）。
3b. 全库扫描没有发现第三类受影响模板；剩余未验证的只有"别名/宏更新累加器"形式（§6.7）。
4. 可选后续：对 u8-rmax-rvv / f16-rmax-rvv 的修复版复用 W04 证明包验证（W04 的证明包是 s8-rmax 的）。
