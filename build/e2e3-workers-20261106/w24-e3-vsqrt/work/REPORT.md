# W24 / E3-18 报告：f32-vsqrt NEON（A）⇔ AVX sqrt（B1）／AVX rsqrt（B2）

## 结论
**完成（待监督者复检与 C1 审核）：`python3 proof/check.py --jobs 32 --run-dir scratch/run5`（空目录）rc=0，`passed: true`，`missing_items: []`；六个 kernel（NEON u4/u8/u16、AVX u8/u16/u32）与 `spec.c::equivalent` 全部在 QCP 中证明（Coq 8.20.1 全部 Qed），三道门禁（调用闭包、Print Assumptions 白名单、非空性见证）全过。**

- 任务 (A↔B1) 差分：完成，2^32 全输入，A 与 B1 等价（观察关系 = 数值相等或都是 NaN）。
- 任务 (A↔B1) QCP 证明（v2 包）：见上面的结论行。覆盖 NEON u4/u8/u16 与 AVX u8/u16/u32 六个 kernel，以及 `spec.c::equivalent`（调用六个 kernel，九对 `outputs_related`）。
- 任务 (A↔B2) 比较：完成（第 2 节）；"换成 Intel 的 rsqrtps 近似表"的敏感性分析**未做**（可选项，本机只有 AMD Zen 4）。
- 候选条件 **C1**（`[VEKTO-C-候选]`）待监督者审核：`input` 后有 `batch/4+3` 个可读 float（NEON 尾部整块 `vld1q_f32`，XNN_OOB_READS）。无 C1 时 NEON 读越界，**原始结论"A 要求比 B1 更多的可读输入"保留**。
- 本包没有人工审核的兼容改写（没有 QCP do-while 崩溃，`manual-rewrites/` 不存在）。

## 最终命令
```
cd work && python3 proof/check.py --jobs 32 --run-dir <空目录>
```
- 运行目录、退出码、日志：运行目录 `work/scratch/run5`（从空目录开始），退出码 0，日志 `work/logs/check-run5.log`，`status.json` 副本在 `work/logs/final/status-run5.json`（121 条命令记录，各子日志在 `scratch/run5/logs/`）。run5 之前的 run1–run4 是失败/开发运行（失败原因见"修改清单"最后一项与"重试记录"），run3 之前带 `--update-lowered`。
- 门禁（`status.json` 的 `gates`）：identity、lowering、unit、qcp_goals_match_lowered、contracts_match、b1_scan、compile、print_assumptions、intrinsic_difftest、call_closure、nonemptiness_witness。
- 退出码约定：0 = 全部通过且无遗留项；3 = 门禁通过但 ledger 列有 missing_items；1 = 某个门禁失败。`ledger.json` 的 `missing_items` 为空。
- 开发期用过 `--update-lowered` 刷新 `proof/lowered/`（只在开发时使用，最终运行不带）。ledger 由 `proof/mkledger.py` 生成（check.py 不调用它）。

## 被比较对象（XNNPACK 867d5a34，`impl/` 逐字节拷贝，sha256 在 ledger，并与 XNNPACK 树逐字节比对）
| 标记 | 文件 | 注册位置（unary-elementwise-config.c） | sha256 |
|---|---|---|---|
| A | `f32-vsqrt-aarch64-neon-sqrt.c`（u4/u8/u16） | :2077 | 8b75a03e4cbfbcedfc3ff45ef9f9e76fafd01b10286fb14a7d7341ab1f09f539 |
| B1 | `f32-vsqrt-avx-sqrt.c`（u8/u16/u32） | :2107 | b2f7e5043b5641dbcec15d140baceac69d61537db292e10a4249a73ecfd11a52 |
| B2 | `f32-vsqrt-avx-rsqrt.c`（u16 等） | :2092 | f063e4ca15ddf5f38a43b1f4972c3f62e2c60f176e98fc091fb73d6b7abb7e51 |

kernel 契约：batch 为字节数，非零且是 4 的倍数；params 不使用；输出只写；无对齐要求。

## 1. A↔B1 差分（2^32 全输入）
- 方法：`difftest/harness.c`；每个 2^20 的块（4096 块）分别用"单次调用"与"随机长度分段（含尾部）"两种喂法；NEON 用 zig（aarch64 静态）+ qemu-aarch64 7.2，AVX 用 gcc -O2 -mavx；预言机 `(float)sqrt((double)x)`（double 舍入后再转 float 对 sqrt 无二次舍入问题，等于正确舍入）。脚本 `difftest/run_exh.sh`、汇总 `difftest/compare_exh.py` → `logs/exh/summary.json`。
- 结果：
  - A 与 B1 与正确舍入的预言机在全部 4096 块都相等（NaN 视为同一类）；NEON u4/u8/u16、AVX u8/u16/u32 全部变体一致；NaN 输出共 2155872254 个。
  - 数值相等或都是 NaN 的违例数：0。
  - **比特级不等（原始，保留）：** 负的有限非零输入与 -Inf：x86 输出 0xFFC00000（default NaN，符号位置位），NEON 输出 0x7FC00000。NaN 输入的 payload 两侧一致，±0 一致。共 2041 个块有这类比特差；`logs/nan_classes.json` 抽查 6 块，只有这一类。所以观察关系不能用 `same_bits`，用"数值相等或都是 NaN"。
- qemu 7.2 偶发段错误一次（`exh.neon_u8` shard 121）：用 qemu 7.2 与 11.1.3 重跑同一分片，均 rc=0 且输出相同，已修补合并文件（`difftest/rerun_shard.sh`）。
- 越界读事实（C1 的依据）：A 的尾部加载 `xnn_load_tail_f32` 标了 `XNN_OOB_READS`，整块 `vld1q_f32`，尾部长度 1/2/3 时最多多读 3 个 float；B1 用 maskload，不越界读。qemu 里 A 在无冗余、尾长 1/2/3 时 SIGSEGV，B1 正常。XNNPACK 约定调用者留 `XNN_EXTRA_BYTES`（≥16 字节）读冗余。

## 2. A↔B2（rsqrt，不做证明）
- 参考：correctly rounded sqrt。`difftest/ulp.c`（2^32 全输入，128 分片）、`ulp_agg.py` → `logs/ulp_summary.json`；`difftest/special.c` → `logs/special_values.txt`。
- XNNPACK 的验收（`test/unary-ops.h`，`SquareRoot`）：fp32 容差 `|y_ref*(1+2eps)| - |y_ref|`，输入域 [eps, FLT_MAX/4]；`IsInSupportedRange` 跳过 NaN/Inf 参考值（TODO b/404943039：inf 输入产生 NaN）；`special_values` 用输入 {0,-0,1,-1}、期望 {0,-0,1,NaN}，1 ulp。
- 结果（运行机 AMD EPYC 9654 / Zen 4；rsqrtps 的近似表在 Intel 与 AMD 不同，下面数字只对本机成立）：

| 输入区间 | 结果 |
|---|---|
| 测试域 [eps, max/4] | 最大 3 ulp，最大相对误差 2.18e-7，容差失败 0 |
| 正规数 < eps | 最大 3 ulp，容差失败 0 |
| (max/4, max] | 最大 4 ulp，容差失败 0（域外） |
| 正的非规格数（8388607 个） | 全部输出 NaN（正确是有限值），域外 |
| +Inf | NaN（正确是 +Inf），被测试跳过 |
| 负的非规格数（8388607 个） | +Inf（正确是 NaN），域外 |
| -Inf、负规格数 | NaN（正确） |
| NaN 输入 | NaN |
| ±0 | 正确 |
| special_values {0,-0,1,-1} | 与 B1 逐比特一致（输出 0, -0, 1, NaN），批长 1..40 全部通过 |

- 结论：B2 在 XNNPACK 的测试域内是"合法近似"（≤3 ulp，在 `2*eps` 相对容差内，0 失败）；与 IEEE sqrt 不等价的地方是 +Inf、非规格数及负非规格数，都在测试域之外。B2 的 u8/u16/u32 三个变体彼此逐比特相同。

## 3. 证明包（v2 布局）
```
impl/                          三份原版（sha256 在 ledger，并与 XNNPACK 原树比对）
spec.c                         只含 `equivalent`（Require / Ensure / 六次调用），#include proof/bridge/bridge.c
spec/observation.v             fp32_related / outputs_related
proof/bridge/bridge.c          六个 kernel 的被调合同（与被证单元里的合同逐字符相同，check.py 比对）
proof/bridge/*.v               sqrt_avx / sqrt_neon 的函数式规格、两侧等价引理 sqrt_neon_avx_related
proof/lowered/{avx,neon,bridge}/  规则工具输出、注解单元、QCP goal（check.py 从头重新生成并逐字节比较）
proof/check.py, ledger.json    唯一入口 / 环境前提、条件、来源哈希
contracts/{x86,neon}/          每个 ISA 一份共享 intrinsic 合同库（decls.h.in + lanes/*.v + difftest/）
```
### 流水线
- 预处理：`gcc -E -P -CC -nostdinc -mavx`（x86）与 `zig cc -target aarch64-linux-musl -E ...`（NEON），用最小 shim 头（`proof/lib/shim/`、`proof/lib/shim-neon/`：`immintrin.h`/`arm_neon.h` 里每个 intrinsic 是带占位函数体的单元内定义，由规则工具在调用被重定向后删除；真实的 `f32-avx.h`、`f32-avx-base.h`、`f32-neon.h` 来自 XNNPACK 原树，哈希在 ledger）。
- 规则工具：`rvv_ptr_lower 1.12.0`（vendored 在 `tools-vendor/`，sha256 在 ledger）。x86：153 次改写；NEON：143 次改写（NEON 用 `config-neon-xc.json`，即 X-C：向量实参改为指针形参，避开 B1 缺陷）。0 拒绝。**没有手改源码，没有自写改写脚本。**
- 注解单元：`gen_unit.py` / `gen_unit_neon.py` 把合同库的注解加在工具输出上；`check.py` 做 token 级比对，保证被证程序 = 工具输出。
- QCP：`qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info`；三个单元：AVX（671 个 VC）、NEON（416 个 VC）、bridge（33 个 VC）。

### 规格
- NEON kernel 合同：`batch != 0 && 0 <= batch && batch % 4 == 0 && Zlength(A) == (batch>>2)+3`，`full(input,(batch>>2)+3,A) * undef_full(output,batch>>2)`；Ensure `output = sqrt_neon(sublist(0,batch>>2,A))`。
- AVX kernel 合同：读恰好 `batch>>2` 个 float；环境资源 `IntArray::full(mask_table_avx_f32,14,avx_mask_table)`（文件作用域的 `static const int32_t[14]` 掩码表，见"发现"）。
- `neon_sqrt_ps`（默认 NaN 0x7FC00000）与 `avx_sqrt_ps`（默认 NaN 0xFFC00000）核心相同；`SqrtEquiv.sqrt_neon_avx_related` 证明两者逐 lane `fp32_related`（数值相等或都是 NaN）。
- `equivalent`：三次 NEON、三次 AVX 调用得六个输出，Ensure 直接写九个 `outputs_related`（不另设比较器程序，观察关系在 Ensure 中陈述）。
- 条件：C1（输入多 3 个可读 float）；`0 <= batch`（`size_t` 在 QCP 里是 Z，显式陈述非负；`size_t` 本来就不为负，不是缩小输入域）。

### 门禁结果（run 的 `status.json`）
- 调用闭包：AVX 与 NEON 单元里每个被调函数要么是有证明函数体的 `xnn_*`（`xnn_load_tail_f32`、`xnn_store_tail_f32`、`xnn_loadu_f32`、`xnn_storeu_f32`、`xnn_sqrt_f32`），要么是合同库中的 intrinsic（`qcpo__mm*` / `qcpo_v*`），要么是 `qcp_assert`；`equivalent` 的被调集合恰为六个 kernel（比较了合同文本）。没有使用"平凡转发 wrapper"例外。
- Print Assumptions：AVX 598 个、NEON 354 个、bridge 33 个 obligation（含策略引理）；出现的公理全部在 `proof/assumptions-allowlist.txt`（Coq 标准库的 5 条、QCP 的 sizeof/eval_addr 参数与公理，用户 11-07 已批准）。本包的 .v 源文件里没有 Admitted/Axiom/Parameter（check.py 对每个源文件做文本检查）。
- 非空性见证：三个具体内存状态（AVX kernel 合同、NEON kernel 合同、`equivalent`）满足相应 Require，statement 由 QCP goal 生成，Print Assumptions 只含白名单公理。
- B1 扫描：`python3 proof/lib/scan_goal.py <flat_goal.v>`（与 w18 的 `tools/scan_goal.py` 逐字节相同，check.py 对三个 goal 全部运行并要求 0 个重复地址 LHS）：
  - AVX：`TOTAL: 671 VCs, 1518 LHS atoms examined, 0 VCs with duplicate-address LHS`
  - NEON：`TOTAL: 416 VCs, 904 LHS atoms examined, 0 VCs with duplicate-address LHS`
  - bridge：`TOTAL: 33 VCs, 152 LHS atoms examined, 0 VCs with duplicate-address LHS`
- intrinsic 合同库：每 ISA 一个共享库（`contracts/x86/{decls.h.in,lanes/*}`、`contracts/neon/...`），合同为函数式（lane = 具名 Coq 函数作用于输入 lane），sha256 在 ledger；差分：
  - AVX（真机 gcc -mavx，MXCSR RNE）：29207 例（sqrt 25600 个 8-lane 列表 = 204800 lane，loadu/cast/extract/movehl/storeu/storel/store_ss/maskload 等），Coq `DiffCheck` 全部一致。
  - NEON（aarch64 intrinsics 在 qemu-aarch64 7.2，FPCR 默认 RN/FZ=0）：16800 例（sqrt 13600 个 4-lane 列表 = 54400 lane，ld1q/st1q/st1_low/high/lane0/get_low/get_high），全部一致。
  - 输出哈希与例数在 ledger，check.py 重新生成后比对。

## 修改清单
- 对原始源码：无。`impl/` 只有三份逐字节原版。
- 规则工具输出：`proof/lowered/{avx,neon}/lower/`（工具 1.12.0，X-C 用于 NEON）；无人工补丁。
- 新增 shim（预处理用的头文件替身，非 kernel 函数体）：`proof/lib/shim/`、`proof/lib/shim-neon/`。
- 新增条件：C1、`0 <= batch`（上文）。
- 新增合同库：`contracts/x86`、`contracts/neon`（每 ISA 一份，lane 函数、合同、差分）。
- check.py 与 gates 的修补（门禁实现问题，没有放松任何检查）：AUXLib 的模块名 `Axioms` 出现在 `Require Import` 行里，不应被"禁用声明"文本检查误判（现在先去掉 Require 语句再检查）；`function_defs` 正则支持"函数名独占一行"的定义；见证公理按限定名后缀匹配；Coq 构建阶段把策略证明与单元 goal 分成两级（goal 依赖策略证明）。

## 发现的问题与建议
- **全局只读表 `mask_table_avx_f32`**：文件作用域 `static const int32_t[14]`，QCP 需要把它写进 Require（`IntArray::full(mask_table_avx_f32, 14, avx_mask_table)`）。这是环境资源，`avx_mask_table` 是合同库里的具名常量，`_mm256_loadu_si256` 的差分覆盖了读表。建议规则工具/README 把"文件作用域只读表"写成标准做法。
- **预处理流程的 shim 形态**：用"仅声明"的 intrinsic shim 会触发 `X-C post-condition violated`（INTERNAL）；用真 clang 头会触发 R31（整个 immintrin.h 被内联）。带占位函数体的最小 shim 可行。建议在 rule tool README 记录。
- **NEON X-C**：v1.12 的 X-C 对 NEON 的向量实参给出 143 次改写，B1 扫描 0 命中。
- **qemu 7.2 偶发段错误**（见第 1 节）。
- B1（QCP 按值结构体缺陷）：本包所有写堆的被调函数都是指针形参，三个 goal 的扫描均为 0。
- 重试记录：check.py 完整运行共 5 次，前几次失败原因都是门禁实现问题（见"修改清单"最后一项），不是证明失败；每次失败后只修门禁，不改规格。
- 下一步（可选）：Intel rsqrt 近似表的敏感性分析；监督者审核 C1。
