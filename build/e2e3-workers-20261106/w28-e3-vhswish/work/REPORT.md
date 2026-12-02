# W28 / E3-37 报告：f32-vhswish NEON（A）⇔ RVV u4v（B）

## 结论（阶段 1：差分与 L1 分析完成；证明包进行中）

**原始 A ≠ B（观察关系"数值相等或都是 NaN"）：2^32 个单 lane 输入中 1,160,927,381 个（27.0%）数值不同，全部是舍入差异；NaN、±Inf、±0 的处理两侧一致（NaN 与数值错配 0、Inf 与有限值错配 0）。两侧都在 XNNPACK 测试容差内（`TolMixed(y_ref, 5e-6, 1e-5)`，整个 float 域 0 次越界），按 L3 属于"观察关系型"的合法数值策略差异，不是 bug。**
证明包（带容差观察关系下的等价、三个 VLEN）尚未完成，见"下一步"。

## 1. 被比较对象（XNNPACK 867d5a34，`git status` 干净）

| 标记 | 文件 | 注册位置 | sha256 |
|---|---|---|---|
| A | `src/f32-vhswish/gen/f32-vhswish-neon.c`，函数 `xnn_f32_vhswish_ukernel__neon_u16` | `unary-elementwise-config.c:1281`（ARM64；1274 是 ARM32 同函数） | b54457491183a8c20f45eb40451c848d596a48f9fe15307387a419013ca10398 |
| B | `src/f32-vhswish/gen/f32-vhswish-rvv-u4v.c`，函数 `xnn_f32_vhswish_ukernel__rvv_u4v` | `unary-elementwise-config.c:1327` | 8f8b1143735df0fd74b879985e70c68fd0a9a666b8d7d077491c5d747d7a84b5 |

`impl/` 下为逐字节原版（`impl.sha256`）。A 文件里还有 u4/u8 两个变体，未注册（config 只用 u16），不在本包范围。

契约（两侧相同）：`void f(size_t batch, const float* input, float* output, const struct xnn_f32_default_params* params)`；`batch` 是字节数，必须是 4 的倍数且非零（assert）；`params` 不使用；元素逐 lane 独立，没有从 `output` 读初值。A 有 `XNN_OOB_READS`（尾部整向量加载），B 用 `vsetvl` 精确读写。
HVX 不做（BRIEF）。

## 2. 两侧算法（分歧点）

| | A（NEON，也是 scalar/SSE2/AVX/FMA3/HVX 共用的公式） | B（RVV） |
|---|---|---|
| 公式 | `acc = fma(x, sixth, 0.5)`；`acc = max(acc, 0)`；`acc = min(acc, 1)`；`out = acc * x` | `t = x + 3`；`v = x * sixth`；`t = max(t, 0)`；`t = min(t, 6)`；`out = t * v` |
| 常量 | `sixth = 0x1.555556p-3f`（= 0x3E2AAAAB，比 1/6 大 2.98e-8 倍） | 同一个 `sixth` |
| 融合 | `vfmaq_f32`（`__ARM_FEATURE_FMA`），一次舍入 | 无融合，`x+3`、`x*sixth`、乘积各舍入一次 |
| max/min 对 NaN | `vmaxq/vminq`：任一为 NaN 则结果为 NaN | `vfmax/vfmin`：丢弃 NaN 操作数（返回另一个） |

NaN 分析：A 中 x 为 NaN 时 `acc` 是 NaN，经 max/min 保持，最后得 NaN。B 中 x 为 NaN 时 `t` 是 NaN，max/min 把它换成 0，但 `v = x*sixth` 是 NaN，最后 `0 * NaN = NaN`。所以**与 XNN-005 不同，这里的钳位不会把 NaN 变成有限值**（最后一步乘以 x 或 x*sixth 把 NaN 带回来）。x = -Inf：两侧都得 `0 * -Inf = NaN`。x = +Inf：两侧都得 +Inf。实测：NaN 输入 2^24-2 个 + (-Inf) 共 16,777,215 个输出为 NaN，两侧完全一致（仅 payload/符号不同，观察关系允许）。**因此本对不依赖 P-NaN 的裁定，无需 `[VEKTO-C-候选]` NaN 条件。**

## 3. 差分结果

### 3.1 单 lane 2^32 穷举（真实内核编译后在 qemu 上运行）
- 驱动 `difftest/drv.c` 调用**原版** kernel（`xnn_f32_vhswish_ukernel__neon_u16` 在 qemu-aarch64-static，`...rvv_u4v` 在 qemu-riscv64-static），输入 = 位模式 0..2^32-1，分 256 片，每片 2^24 个 lane 作为一次整核调用的批量；`difftest/cmp.c` 逐 lane 比较。
- 命令：`bash difftest/run_exh.sh <VLEN> <ta_all_1s>`（`difftest/run_shard.sh` 起 NEON/RVV 两个 qemu 经 FIFO 喂给比较器）。日志 `logs/exh-vlen{128,256,512}-tafalse/`、`logs/exh-vlen128-tatrue/`（`total.txt` 是汇总）。
- 结果（四次完全相同）：

| 配置 | lane 数 | 比特相同 | 数值不同 | NaN 与数值错配 | 仅 NaN payload 不同 | 最大 ulp 差 |
|---|---|---|---|---|---|---|
| VLEN 128, ta_all_1s=false | 4294967296 | 3117262702 | **1160927381** | 0 | 16777213 | 6291455 |
| VLEN 256 | 同 | 同 | 同 | 0 | 同 | 同 |
| VLEN 512 | 同 | 同 | 同 | 0 | 同 | 同 |
| VLEN 128, ta_all_1s=true | 同 | 同 | 同 | 0 | 同 | 同 |

- qemu-riscv64 7.2 有偶发段错误（rc=139）：VLEN 128 那次有 1 个分片、VLEN 512 有 1 个分片崩溃，脚本自动重跑该分片（每次尝试记在 `attempts.txt`，失败现场保存为 `shard*.failed*.txt`），重跑通过；其余分片一次通过。不是结果问题。
- 最小反例（`x = 0x3f000000 = 0.5`）：A = 0x3e955555，B = 0x3e955556（1 ulp）。（`logs` 里的 EX 行有更多。）
- ulp 差最大 6291455 出在 x ≈ -3（`x+3` 相消，A 的 `fma(x, sixth, .5)` 因为 `3*sixth > 0.5` 在 x < -2.99999991 就已经是负数而被钳成 0，B 的 `x+3` 在 -3 < x 时为小正数），此时输出本身极小（绝对差 ≤ 1.3e-7），不是大误差。

### 3.2 原生 C 模型（`difftest/model.c`，`model2.c`）
两侧 lane 函数的标量模型（`fmaf` + NEON/RVV 各自的 NaN 钳位规则）。**对全部 2^32 输入复现了 qemu 的统计数：数值不同 = 1160927381，NaN 与数值错配 = 0。** 之后在整个 float 域上：
- 对 XNNPACK 测试参考（`test/unary-ops.h:279`：`(x/6.0) * max(min(x+3.0, 6.0), 0.0)`，double 算，转 float）和容差 `TolMixed(y_ref, 5e-6f, 1e-5f)`：**A、B 在测试域 [-4,4]（2164260866 个有限输入）和整个有限 float 域都是 0 次越界**。域内 A、B 的最大绝对误差都是 2.38e-7。`logs/model.out`。
- A、B 之间：有限值最大绝对差只在 |x| 很大时大（相对 ≈ 1.5e-7）；`max |A-B| / max(1e-5, 2e-5·|A|) = 0.0119`（x = 0x3fafa87e），也就是离"两倍 tester 容差"还有约 84 倍余量；没有 Inf 与有限值错配（`logs/model2.out`）。

### 3.3 整核各种长度（`difftest/run_lens.sh`，`logs/lens.out`）
长度 1..130、191–193、255–257、511–513、1000、1023–1025、2049、4099，每个长度 6 类输入（随机位、特殊值、测试域、±3 附近、极大值/Inf/NaN、极小/次正规），共 1350 个用例 139530 个 lane，VLEN 128/256/512 × ta_all_1s false/true 共 6 次：**每个 lane 上 A 的输出等于 A 的 lane 模型，B 的输出等于 B 的 lane 模型（0 个例外）**，A≠B 的 lane 数每次 57570，NaN 与数值错配 0。输入/输出缓冲区用 mmap 守卫页，B 的输入输出精确无余量。

### 3.4 A 的尾部多读（C-015 同类）
`difftest/run_oob.sh`（`logs/oob.out`）：输入后面紧跟守卫页，尾部非空（n mod 4 ≠ 0）时可读的额外 float 少于 3 个就段错误，3 个则通过；n 是 16 的倍数（无尾部）时不需要额外字节。与 C-015 一致：`input` 后需要 `batch/4 + 3` 个可读 float（`XNN_EXTRA_BYTES` = 16 字节 ≥ 12）。没有该条件时 NEON 一侧是越界读（UB），不是输出不等。

## 4. L1/L3 分析
1. 反例（x = 0.5 等）是普通输入，XNNPACK 接受，不加输入条件。
2. 参考语义：`test/unary-ops.h` 的 `HardSwish`（double 参考，`TolMixed(y_ref, 5e-6, 1e-5)`，测试域 [-4,4]）。A 与 B 都在容差内（上面 3.2）。f32-vhswish 的 scalar/SSE/AVX/FMA3/HVX/NEON 都用 A 的公式，只有 RVV 用 B 的公式（对应参考实现的结构）。→ 两侧都与参考语义一致，差异只是舍入策略不同，没有一侧"错"。
3. L3 观察关系型：限制输入域没有意义；改用带容差的观察关系，依据 tester 容差。**这个放宽的观察关系是 `[VEKTO-C-候选]`，待监督者审核**（见 §5）。原始的"A ≠ B"保留为主结论。
4. 可选的 B_fixed（把 RVV 改成 `vfmadd.vf` + 钳位 [0,1] + 乘 x，位精确等于 A）不是 bug 修复（B 在容差内），暂不做；如果监督者想要严格关系下的等价结果，可以作为补充。

## 5. 带容差观察关系（设计，待审）
`outputs_related(a, b)`（每个 float 输出 lane）：
- a、b 都是 NaN；或
- a、b 数值相等（含 ±0、同号 ±Inf）；或
- a、b 都有限，且 `|a − b| ≤ 1e-5 + 2e-5·|a|`。

依据：tester 要求 `|y − y_ref| ≤ max(5e-6, 1e-5·|y_ref|)`，两个都合格的实现之间差不超过两倍容差；上式是该两倍容差的一个（稍宽松的）版本，且 2^32 实测最大比值只有它的 1.2%。具体常数在证明阶段会再按证明需要核对，不会比两倍 tester 容差更宽。

## 6. 下一步（证明包）
1. 规则工具 v1.12.1 生成：NEON `--isa neon --preprocessed --config tools/rvv_ptr_lower/config-neon-xc.json`，RVV `--isa rvv` 默认配置。
2. 合同库：NEON（取自 W24/W27 的共享合同并补 `vfmaq/vmaxq/vminq/vmulq` 的函数式合同和差分）、RVV（`vle32/vse32/vfadd.vf/vfmul.vf/vfmul.vv/vfmax.vf/vfmin.vf/vsetvl`，参考 W10/W08）。
3. 核心 Coq 引理：对所有 fp32 位模式，A 的 lane 函数与 B 的 lane 函数满足 `outputs_related`（Flocq 舍入误差分析，分区间）。
4. QCP 证明两个整核（B 的三个 VLEN），`spec.c::equivalent`，`proof/check.py` 门禁。

## 最终命令 / 运行目录
（尚无最终 `check.py`；差分命令见各节。）

## 修改清单
- 没有修改任何 XNNPACK 原文件，也没有修改仓库其他文件；所有写入都在 `work/`。
- 没有规则工具输出、没有新增 shim、没有新增条件（容差观察关系和 C-015 类前提在证明阶段加，见 §5）。

## 发现的问题
- qemu-riscv64 7.2 偶发段错误（已知，脚本重试，见 3.1）。
- 本对没有发现 XNNPACK 实现缺陷；差异是合法的数值策略差异。
