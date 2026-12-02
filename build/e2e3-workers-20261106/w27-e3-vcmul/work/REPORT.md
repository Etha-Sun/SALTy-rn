# W27 / E3-38 报告：f32-vcmul NEON（A）⇔ FMA3（B）

## 结论
**反例（已在 Coq 中证明）：`equivalent` 不成立。** A（NEON u8，AArch64）与 B（FMA3 u16，x86）在观察关系"数值相等或都是 NaN"下不等价，n = 16（B 的一个完整 u16 块）时有具体反例，且输入无 NaN：
- 有限值：两侧结果相差 1 ulp 量级（NEON 逐个乘积舍入，FMA3 的 u16 主循环把第二个乘积融合）；
- 溢出：`a = (-FLT_MAX, -FLT_MAX)`、`b = (1.012446, 1.790316)`，NEON 得 NaN（`-Inf - -Inf`），FMA3 得 `-Inf`。

两个原版 kernel 各自已证明等于一个具名 Coq 函数（`cmul_neon`、`cmul_fma3`，均为 QCP 符号执行 + Coq 证明，无 Admitted/新增公理），反例由这两个已证合同推出（`proof/bridge/Cex.v`）。另证了条件结论：`0 ≤ n < 16` 时 `cmul_neon = cmul_fma3`（`Equiv.v`，即不含 u16 块时两侧一致）。
这是 L1 意义下的"合法数值策略差异"，不是 XNNPACK 的实现 bug：XNNPACK 的 tester 只要求相对误差 ≤ 1e-4（见 §4）。
包状态：`proof/check.py` 全部门禁通过，rc = 3（`ledger.json` 的 `missing_items` 登记了被反驳的 `equivalent`，设计如此）。

## 1. 最终命令、退出码、日志
| 项 | 值 |
|---|---|
| 最终命令 | `cd work; python3 proof/check.py --jobs 32 --run-dir work/scratch/final`（空目录；不带 `--update-lowered`） |
| 退出码 | **3**（3 = 全部门禁通过且 `missing_items` 非空） |
| 运行目录 / 日志 | `scratch/final/`（`status.json`、`logs/`）；控制台 `logs/final.log`；起止时间 `logs/final.{start,end}` |
| 门禁（status.json） | identity、lowering、unit、qcp_goals_match_lowered、contracts_match、b1_scan、compile、print_assumptions、intrinsic_difftest、call_closure、nonemptiness_witness：11 项全部为 true（`passed=false` 仅因 `missing_items` 非空；B1 扫描 avx 222 VC / neon 218 VC / bridge 9 VC，重复地址 LHS 均为 0）；墙钟 4819 s |
| 开发期完整运行 | `scratch/run2`（带 `--update-lowered`，生成 `proof/lowered`，rc=3，墙钟 3395 s，并行任务总和 7724 s，无 OOM） |

重试记录：
1. 第一次完整运行（`scratch/run1`）在 Final.v 失败：NEON 一侧 `Print Assumptions` 引用了不存在的 strategy14/15（NEON 只有 13 个 strategy，FMA3 有 15 个）。修复 `proof/lib/genvc_cmul.py`（`STRAT_FIELDS` 按 ISA 区分）后重跑，通过。
2. 第二次运行（`run2` 的第一次尝试）在 identity 门禁停止：我改了 `genvc_cmul.py` 后没有重新生成 ledger。重新生成 ledger 后重跑，通过。（门禁按设计工作。）
3. 单独跑的整库差分测试 `logs/dtfull-{x86,neon}.log` 作废：上一轮上下文中残留的同名进程和新启动的进程使用同一目录，DiffData.vo 被互相覆盖，出现 "Can't open ./DiffData.vo"。权威结果是 `check.py` 内部各自独立目录的 `difftest-avx`、`difftest-neon`（rc=0，用例数与 ledger 一致）。
4. `sleep` 超过工具 120 s 上限会被终止（rc=143），已改用短轮询。没有残留的 coqc/qcp（见 §10）。

## 2. 被比较对象（XNNPACK 867d5a34，`impl/` 逐字节相同，check.py 与 XNNPACK 原文件比对）
| 标记 | 文件 | 注册位置 | sha256 |
|---|---|---|---|
| A | `src/f32-vcmul/gen/f32-vcmul-neon-u8.c` | cmul-config.c:50 | 4bce2e3084b2a80fade4ece87cf4ea30878a14f50041bc09408fc92289738074 |
| B | `src/f32-vcmul/gen/f32-vcmul-fma3-u16.c` | cmul-config.c:62 | d716807a17b7e1f71dc59a082701964bd8c178f108d00bd66a6620d883cd48de |

布局：split（re[0..n) | im[0..n)），`batch` 为每半的字节数（4 的倍数），n = batch/4，params 不使用，`XNN_OOB_READS`（尾部整向量读取）。
头文件：两个 kernel 只包含 `<assert.h> <stddef.h> <stdint.h> <immintrin.h>/<arm_neon.h>` 与 `src/xnnpack/{common,microparams,vbinary}.h`；后三个由 `proof/lib/shim*/include` 提供（宏定义，纳入 `proof/lib` 树哈希），所以不读取 XNNPACK 头文件，`ledger.xnnpack_headers` 为空。

## 3. 证明结构
- **规则工具**：`tools-vendor/rvv_ptr_lower`，版本 1.12.1，sha256 930b533a…19d08；x86 `--isa x86 --preprocessed`，NEON `--isa neon --preprocessed --config config-neon-xc.json`（sha256 5b066e6f…7d14b，X-C 出参形式，避开 B1）。**没有发现工具缺口，没有手改源码，没有人工兼容补丁。**
  - 交叉核对：仓库当前工具已是 1.13.0；用它在同样的预处理单元上重跑，`unit.normalized.c` 与 qcp 头文件逐字节相同，只有 json 里的版本号字符串不同（`logs/tool113_*.log`、`scratch/t113.sh`）。
- **kernel 合同**（`proof/bridge/bridge.c`，与 unit 内证明的合同逐字相同，由 check.py 比对）：输出 = `cmul_neon(A, B, batch>>2)` / `cmul_fma3(A, B, batch>>2)`，输入不变。
  - `cmul_neon`：每个 lane 的实部 `vmlsq(mul(ar,br), ai, bi)` = `ar*br - ai*bi`，虚部 `vmlaq(mul(ar,bi), ai, br)`；每个乘积都舍入（源码级语义，见 §5）。
  - `cmul_fma3`：`i < 16*(n/16)`（u16 主循环）：`re = fnmadd(ai, bi, mul(ar, br))`、`im = fmadd(ai, br, mul(ar, bi))`（第二个乘积融合）；其余（4 宽循环与尾部）：`sub/add(mul, mul)`，两次舍入。
- **反驳**（`proof/bridge/Cex.v`）：`vcmul_not_related`（溢出输入）与 `vcmul_not_related_finite`（有限输入，NEON 位模式 3198337784，FMA3 位模式 3198337787）。两者都由两个具名函数的 lane 函数（Flocq binary32 算术）用 `vm_compute` 算出。
- **条件等价**（`proof/bridge/Equiv.v`）：`cmul_neon_fma3_small`：`0 ≤ n < 16` 时两函数相等。
- **`spec.c`**：只含 `equivalent`、输入域、`outputs_related` 与调用过程；`equivalent` 的 VC 由 QCP 符号执行生成（bridge 9 条），**不证明**（已被反驳）。
- **观察关系**（`spec/observation.v`）：`fp32_related x y = fp32_eq x y \/ (fp32_isNaN x /\ fp32_isNaN y)`，`outputs_related = Forall2 fp32_related`。IEEE 数值相等（+0 = -0），NaN 的 payload 和符号不比较（AArch64 默认 NaN 0x7FC00000，x86 为 0xFFC00000）。
- **intrinsic**：共享合同库 `contracts/x86`（`decls.h.in`、`lanes/{LaneBase,AvxLanes,AvxLists}.v`）和 `contracts/neon`（`decls.h.in`、`lanes/{NeonLanes,NeonLists}.v`），ledger 记录 sha256；合同写成函数式（lane = 具名 Coq 函数）。库里仍含 vsqrt 工作留下的函数（共享库，不按 kernel 复制），差分测试里的 `sqrt_*` 用例就是它们。
- **差分测试（忠实性证据，不是证明）**：x86 用 gcc 在本机真实 AVX/FMA 上运行，144515 例（其中算术类 112800：mul/add/sub/fmadd/fnmadd 的 256/128 位各 13800–19800 例，及 load/store/extract/movehl 等）；NEON 用 aarch64 交叉编译在 qemu-aarch64 上运行，78186 例（算术类 60000：mul/mla/mls 各 20000 例，及 ld1q/st1/get_low/get_high 等）。每个具名 Coq 函数在 Coq 里（`DiffCheck.v`）与真实指令输出逐例比对，rc=0。数据 sha256 在 ledger。
- **Print Assumptions**：unit_avx 187 条、unit_neon 183 条、bridge 定理 3 条，全部落在白名单（`proof/assumptions-allowlist.txt`，含 `addr_of_arrow_field`）内；没有 Admitted/Axiom/Parameter（check.py 对生成的证明文本做禁词检查）。
- **非空性见证**（3 个，Coq 证明，`proof/witness/{Kernel,Bridge}.v`）：两个 kernel 合同和 `equivalent` 的前置条件在 `batch = 4`（n = 1，输入各 5 个 +0.0，输出未定义）上具体可满足；语句从 QCP 的 `*_safety_wit_1` goal 机械生成。
- **调用闭包**：每个被调函数都是已证函数体（两个 kernel）或来自 intrinsic 合同库（`qcpo_*`/`qcp_copy_float32x4_t`）；`equivalent` 只调用两个 kernel，合同与 unit 内相同。
- **B1 扫描**（`python3 proof/lib/scan_goal.py <goal>`，等价于 w18 的 `scan_goal.py`，由 check.py 对 3 个 goal 文件各跑一次）：avx `222 VCs, 993 LHS atoms examined, 0 VCs with duplicate-address LHS`；neon `218 VCs, 1067 atoms, 0`；bridge `9 VCs, 25 atoms, 0`。日志 `scratch/final/logs/b1-scan-*.log`。NEON 一侧是 X-C 形式，没有按值结构体实参。

## 4. 差分测试（任务 1，`difftest/`，日志 `logs/`）
- 用例：10645 个（长度 1..80、95–97、100、127–129、191–193、255–257、1000、1023；模式：XNNPACK 测试分布、随机比特、中等指数、特殊值混合、抵消型）。驱动 `drv.c` 用 mmap 守卫页：输入后恰好 16 字节可读，输出无余量。
- 参考模型：U = 两个乘积都舍入；F = 第二个乘积融合（`fmaf`）；P16 = 前 `16*(n/16)` 个 lane 融合、其余不融合。
- 结果（观察关系 = 数值相等或都是 NaN，不等数）：
  - NEON clang `-ffp-contract=on`（clang 默认）= F（0 不等）；NEON `-ffp-contract=off` = U（0 不等）。
  - FMA3（gcc `-ffp-contract=off`、clang）= P16（0 不等）。gcc 默认（fast）会过度融合，不等于 P16。
  - A(on) vs B：29277 个不等，全部落在 B 的非 16 块（4 宽循环/尾部）lane；A(off) vs B：115485 个不等，全部落在 B 的 16 块 lane。
  - 有限值不等：最大 `|A-B|/(|p|+|q|)` = 1.192e-07 = 2^-23；有限输入下溢出会造成 A=Inf、B=NaN 或反过来（融合的一边保持 Inf，不融合一边 Inf-Inf=NaN）。
- XNNPACK 自带 tester（`test/vcmul-microkernel-tester.h`，f32）条件复现（re∈[1,10)、im∈[0.01,0.1)，容差 `|y-y_ref| <= |y_ref|*1e-4`，double 参考）：1995 个用例、304590 个元素；A(on)、A(off)、B 的最大相对误差都约 1.17e-7，容差违例 0。A(on) 与 B 有 2697/304590 个元素不同，最大相对差 1.19e-7。日志 `logs/tester_range.log`。
- **L1 判断**：XNNPACK 接受两种实现（调用方只需要近似复数乘法，tester 容差 1e-4），所以这是**合法的数值策略差异**；原始的不等价结论保留，没有靠加条件去"证明"。

## 5. NEON 建模的设计问题（请监督者裁定）
`vmlaq_f32/vmlsq_f32` 的 ACLE 语义是"不融合"，是否融合取决于编译器（clang 默认融合；XNNPACK 的 CMake 对 GNU 另加 `-ffp-contract=off`）。**我采用源码级语义 = 不融合**，ledger 记录前提 `-ffp-contract=off`，并把"clang 默认下 A = F（融合）"写成编译器相关的说明。结论的稳健性：若改成融合语义，A 与 B 的主循环 lane 一致，但 4 宽循环与尾部 lane 反过来不一致（A(on) vs B 的 29277 个不等，见 §4），所以**无论采用哪种语义，`equivalent` 都不成立**。

## 6. P-NaN 判断（`SUPERVISOR-NOTICE-pnan.md`）
- 本对的不等价**与 NaN 处理无关**：有限输入就不等价（1 ulp 量级），溢出输入给出的 NaN/Inf 分歧也来自"融合与否"（`Inf - Inf` 对 `fused(-Inf + exact)`），不是钳位、操作数顺序或 NaN 传播规则。两个 kernel 都没有 min/max/clamp。某个 lane 的四个操作数（ar, ai, br, bi）里只要有 NaN，该 lane 的两个乘积之一是 NaN，随后的 sub/add/fnmadd/fmadd 也得 NaN，两侧都是 NaN，观察关系成立；所以 NaN 输入不是不等价的来源（NaN 只在"溢出后 Inf-Inf"这条路径上以结果形式出现）。
- 因此 **C-017（输入无 NaN）对本对没有帮助**：反例本身就是无 NaN 输入。我没有采用 C-017，`spec.c` 里没有 `[VEKTO-C-017]` 标记。
- **有没有简单修复**：没有"NaN 类"的简单修复。能让两侧一致的最小改动是取消融合（把 B 的 u16 块里的 `fnmadd/fmadd` 改成 `mul` + `sub/add`，或在 A 里改成显式 `vfmaq`），这是**改变数值策略和性能目标**，不是修一个 bug，不属于"交换钳位操作数"那一类。我没有做 `variants/` 变体；如果监督者要求，我可以做 B_fixed（unfused u16 块，标 `[VEKTO-V-候选]`），它需要第三个 unit 的整套流水（预估与本包的 x86 unit 同量级，约 1 小时）。

## 7. 条件与标记
- `[VEKTO-C-候选]` **C1**：每个输入有 `2n+3` 个可读 float（两个 kernel 对 1..3 个 float 的尾部都整向量读，`XNN_OOB_READS`；XNNPACK 保证输入缓冲区后有 `XNN_EXTRA_BYTES`）。依据：kernel 源码与 `XNN_EXTRA_BYTES` 约定。请审核。
- **C2**（类型）：`0 <= (batch >> 2)`：`size_t` 在 QCP 里是 Z，必须显式写非负。
- `[VEKTO-C-018]`：规格只覆盖**两个输入与输出互不重叠**的调用（Require 里用分离合取）。**不覆盖原地调用**（输出等于某个输入；XNNPACK 支持并测试原地调用，所以这是建模限制，不是 XNNPACK 给出的前提）。
- 没有其他条件：不缩小输入域，没有放宽观察关系，没有引入公理。
- 环境前提（ledger）：x86 MXCSR = RNE，DAZ/FTZ 关闭，`-mavx`；AArch64 `FPCR.RMode = RN`、`FZ = 0`、`DN = 0`；NEON 编译前提 `-ffp-contract=off`（§5）；LP64 小端。

## 8. 修改清单
- 规则工具输出：`proof/lowered/{avx,neon,bridge}`（由 check.py 重新生成并逐字节比对）。
- 没有新增 shim 函数体；`proof/lib/shim*/include/src/xnnpack/*.h` 只定义 kernel 用到的宏（`XNN_OOB_READS` 等）。
- 合同库：沿用共享库；vcmul 用到的 lane 函数及对应差分测试（x86：mul/add/sub/fmadd/fnmadd/loadu/storeu/extractf128/movehl/store_ss/storel_pi；NEON：vmulq/vmlaq/vmlsq/vld1q/vst1/get_low/get_high）。
- 证明脚本（`proof/lib/{genvc_cmul,recipes_x86,recipes_neon,gen_unit,gen_unit_neon,gates}.py`，`proof/c/*/Model.v.in`、`*.strategies`）：FMA3 一侧的 QCP strategy 共 15 条（NEON 13 条），另有 `kmt` tactic 调整和各 ISA 的 VC recipe；这些只产生证明文本，QCP 与 Coq 对其检查，不改变任何规格。
- 规格侧：`spec.c` 的 Require 加了 `0 <= (batch >> 2)`（C2）与 C1、C-018。

## 9. 发现的问题与下一步
- **主要发现**：XNNPACK `f32-vcmul` 的 FMA3 u16 与 NEON u8 在数值上不一致，原因是主循环（u16 块）融合第二个乘积、4 宽循环和尾部不融合，同一个 kernel 内部也不一致（见 `Equiv.v`：n < 16 时 FMA3 全部走 4 宽/尾部路径，与 NEON 一致）。同一输入的结果取决于 batch 的长度，`n % 16` 以外的 lane 融合与否不同。这是否构成 bug 需要上游判断：tester 容差 1e-4 下无违例；但在溢出边界上会出现 NaN 与 Inf 的分歧。
- 无 QCP 缺陷新增。B1 扫描 0 命中；没有用到按值结构体。
- 下一步（请监督者决定）：(a) 采用 §5 的 NEON 语义建议；(b) 是否需要 B_fixed 变体（§6）；(c) C1 与 C-018 的审核。
- 兼容性提醒：仓库规则工具已升到 1.13.0，本包固定在 vendored 1.12.1（输出等价，见 §3）。

## 10. 进程清理
所有长任务都用 `timeout` 包住在后台运行（coqc ≤ 7200 s，`prlimit --as=34359738368`，`--jobs 32`），结束后用 `pgrep -fa 'coqc|qcp'` 确认没有残留进程：运行结束后 0 个残留 coqc/qcp 进程。时间与 token 由监督者统计。
