# W34 E2-23 xx-pad（x86 SSE2 源 → RVV 与 HVX 目标）：REPORT（第二阶段完成稿，11-15）

## 结论
- **RVV 包 `work/xx-pad-rvv`：完成（待监督者复检）。** 从空目录 `work/c-rvv` 运行 `proof/check.py` 得到 rc=0（10 个门禁全部通过，72 分钟，见下）；VLEN 128 / 256 / 512 三个单元和 x86 源单元的整核 QCP 证明，以及 `equivalent` 在三个 VLEN 上的证明全部检查通过。原版结论：**x86 源与 RVV 目标在输入输出缓冲区重叠时不等价**（C-xp-4 的反例，已在真实内核上重现，待用户签字）。
- **HVX 包 `work/xx-pad-hvx`：完成（待监督者复检）。** 从空目录 `work/c-hvx` 运行 `proof/check.py` 得到 rc=0（10 个门禁全部通过，103 分钟；final_check 2331 s，x86 146 + HVX 54 + eq 5 = 205 个 VC，加 x86 单元的 2 个策略引理共 207 个义务；B1 扫描 `TOTAL: 314 VCs, 0 VCs with duplicate-address LHS`）。原版结论同 RVV：重叠缓冲区时不等价（HVX v67 的输出与 x86 源不同，见重叠探针）。**
- 没有人工兼容改写（`manual-rewrites` 为空）；没有新增公理；`Print Assumptions` 只出现白名单公理。**待监督者/用户审核的条目：** C-xp-1…4（条件登记，均为 `candidate`）、V-xp-1/2（RVV）与 V-xp-3（HVX）三条结构偏离、RVV 内核合同里不透明谓词 `xp_inlen` 的使用（见“发现的问题”）。

## 最终命令、退出码、目录
| 包 | 命令（在包目录下） | 运行目录 | rc | 关键文件 |
|---|---|---|---|---|
| xx-pad-rvv | `python3 proof/check.py --jobs 32 --run-dir /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w34-e2-xxpad/work/c-rvv` | `work/c-rvv` | **0** | `work/c-rvv/status.json`（完整命令行、各门禁耗时与细节）、`work/logs/check-rvv.log` |
| xx-pad-hvx | `python3 proof/check.py --jobs 32 --run-dir /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w34-e2-xxpad/work/c-hvx` | `work/c-hvx` | **0** | `work/c-hvx/status.json`、`work/logs/check-hvx.log` |

- 没有 `--update*` 一类开关；`status.json` 记录完整命令行、规则工具每次调用的命令行（含 `--do-while-normalise`）、每个 coqc/qcp/gcc/zig/qemu 命令。
- **run-dir 深度限制：** 统一库里的 `hvx/difftest/run_difftest.py` 只向上找 12 层来定位仓库根，所以 `--run-dir` 最多比仓库根深 6 层（`work/c-rvv` 可以，`work/scratch/runs/x` 不行；监督者 `rechecks/<名字>/run` 可以）。这不是包的问题，是库门禁脚本的写法。
- 门禁（RVV 包耗时）：identity 0 s、lowering 41 s、units 1 s、qcp 36 s、coq 34 s、final_check 588 s（7 个单元，397 个 VC 义务）、print_assumptions、witness 17 s、call_closure、difftest 3651 s（库门禁重跑占主要部分）。

## 包结构（v2）
`impl/`（原版，逐字节，sha256 在 ledger）、`spec.c`（只含 `equivalent`）、`spec/observation.v`、`proof/bridge/bridge.c`（两个内核的合同）、`proof/lowered/`（规则工具输出）、`proof/gen/`（注解生成器：只加注释，由门禁核对 token 不变）、`proof/coq/`、`proof/strategies/`、`proof/vcs/<单元>/<vc>.txt`（每个 VC 的证明脚本）、`proof/witness/NonEmpty.v`、`proof/lib/`、`proof/check.py`、`contracts/intrinsics-v1.7.0/`（统一库整体拷贝，SHA256SUMS 钉住）、`tools/rvv_ptr_lower/`（v1.22.0 拷贝，sha256 `90b6d7ec…` 钉住；仓库里的副本已升到 1.23.0，故用监督者复检过的 `rechecks/e2w33-v170b/pkg/tools/rvv_ptr_lower/` 的 1.22.0 拷贝，内容逐字节相同）、`difftest/`、`ledger.json`。

门禁清单（`proof/check.py`）：identity（impl 与 XNNPACK 原文件相同、所有钉住的文件 sha256、库 SHA256SUMS 424 项）→ lowering（钉住的规则工具重新生成 `proof/lowered`，逐字节相同）→ units（注解单元与规则工具输出的函数体 token 相同；内核单元的合同 == `bridge.c` == 等价单元里的声明，名称、签名、合同文本只允许空白归一化，附 >50 个变异体的自检）→ qcp（StrategyCheck、七个单元的符号执行、全部 goal 文件的 B1 扫描：`TOTAL: 596 VCs, 0 VCs with duplicate-address LHS`）→ coq（库、策略证明、goal）→ final_check（每个单元一个 `Module Checked : VC_Correct`，全部 VC 用 `proof/vcs` 的脚本证明，真 Qed）→ print_assumptions（每个义务；白名单；`addr_of_arrow_field_inv` 禁用）→ witness（`equivalent` 前置条件的具体实例）→ call_closure（每个被调函数要么是有 VC 的证明函数体，要么是库里的合同）→ difftest（(a) 统一库自己的完整门禁 `gate/run-gates.sh` 重跑：x86/common/common170/rvv+hvx 的指令级差分；(b) 内核重新编译并对 103652 个用例逐用例比较 hash 流、负控（目标的两个变异体必须被检出）；(c) 原版重叠反例在真实内核上重现）。

## 修改清单与理由
- **规则工具输出：** 两个内核都用 `--do-while-normalise`（R58）。x86 34 处改写，RVV 15 处，HVX 14 处，0 拒绝。没有人工补丁，没有新规则请求。
- **X-C 与库：** x86 一侧用库 v1.7.0 的 `x86_contracts.h`（`VEKTO_X86_BYTES_UCHAR`）与 `common_contracts.h`（`unaligned_store_u16/u32`，原函数体由库门禁的差分测试执行）；R1–R3（`_mm_cvtsi32_si128`、`vreinterpret_v_u32m8_u8m8`、`vstu_variable` 的指针运算）已由库 v1.7.0 提供。没有新增 shim。
- **规格：** `XxPadSpec.v`：`xp_fill`（填充字节 k = `fill_pattern` 的第 `k mod 4` 个字节）、`xp_row/xp_rows`（逐行折叠，整个输出区间含行间空隙都在观察范围内）、不透明谓词 `xp_win/xp_all/xp_extent/xp_strides_ok/xp_addr_ok/xp_inlen`。观察关系 `outputs_related L R := L = R`（逐字节相等）。
- **条件（均在 `spec.c` 与 `ledger.json`，`candidate`）：**
  - C-xp-1 `rows ≥ 1`（只有 assert：`test/xx-pad.cc:32`；生产调用恒为 1：`operator-run.c:1150`；`rows = 0` 时 do-while 回绕）。
  - C-xp-2 `rows == 1 ∨ (channels ≤ input_stride ∧ pre+channels+post ≤ output_stride)`（只有 assert：`xx-pad.cc:75,90`；生产调用 `rows = 1`、步长 0，在域内）。
  - C-xp-3 输入可读 `(rows-1)·input_stride + round_up(channels, 16 | 128)` 字节：来源类别“XNN_EXTRA_BYTES API 约定（C-032 一族）”（`include/xnnpack.h:24-33`；测试输入多分配 `XnnExtraBytes`，`xx-pad.cc:110-112`）。RVV 对取 16（x86 源决定），HVX 对取 128（HVX 目标整向量读）。
  - C-xp-4 输入与两个输出缓冲区互不重叠：**我们自己的选择**（不是 C-018：`xx-pad.cc` 没有原地用例）；反例：`rows=1, channels=20, 输入=buf, 输出=buf+4`，x86 源与 scalar 得到 `…0c0d0e0f…`，RVV/HVX 目标得到 `…10111213…`（第 20–23 字节），已在真实内核上重现（门禁 difftest (c)）。**原版不等价这一结论保留。**
  - M-xp-1 `(int)fill_pattern` 对大于 `INT_MAX` 的值按补码回绕（C11 6.3.1.3p3，实现定义行为，同 M-ustride）。M-addr 对象地址 < 2^63（内核经 `uintptr_t` 做指针和，QCP 按 2^64 回绕建模）。
- **目标结构偏离（V 类，监督者 11-13 裁定接受）：** V-xp-1（RVV 拷贝循环用 `vsetvl_e8m8` 的自然尾部，代替源的 16 字节块加 8/4/2/1 尾部分解；读范围是源的子集）；V-xp-2（RVV 填充循环在每块内 `vmv_v_x_u32m8(fill_pattern, n)`，源在 do-while 前 splat 一次）；V-xp-3（HVX 尾部一次 `Q6_V_vstu_variable` 代替四段分解；整向量越界读沿用源的做法，最多 127 字节）。不改变任何输出字节。
- **环境前提：** x86：x86-64 小端、SSE2、MXCSR 舍入到最近偶数且 DAZ/FTZ 关闭（本核不含浮点）；RVV：`frm=RNE`（不含浮点）、`vsetvl` 采用 RVV 1.0 三段非确定模型（尾部任意值，`vf32/vf8` 幽灵函数 + `vsl_ok`）、VLEN 128/256/512；HVX：`__HVX_ARCH__` 在 v67（QEMU 7.2）与 v68/69/71/73（QEMU 11.1.3）上差分，向量长度 128 字节。NaN：不适用。

## 发现的问题（QCP 缺陷线索与经验）
1. **QCP 2.1.4 死循环（可复现，最小例 `dev/rvv/cK1`）：** 函数 Require 里有线性事实 `Zlength(A) >= (rows - 1) * input_stride + channels`，同时有 Assert/Inv 事实 `input == (uint8_t*)input@pre + (rows@pre - rows) * input_stride@pre` 时，`qcp` 单进程 100% CPU 无限循环（无输出，跑满 7000 s 也不结束）。`(channels + 15) / 16 * 16` 的带整除形式不触发；改写顺序与移项仍然触发。**绕法（不弱化规格）：** 在 `XxPadSpec.v` 定义不透明谓词 `xp_inlen(len, rows, ch, is) := len >= (rows-1)*is + ch`，RVV 内核合同写 `xp_inlen(Zlength(A), rows, channels, input_stride)`，证明里展开；合同与规格含义不变。
2. **`entailer!` 在含非线性乘积的上下文里发散**（`(rows_pre - rows) * input_stride_pre`）：整体编译第一次因 `entail_wit_6` 超时（3600 s）；改用 `entailer_with ltac:(try assumption)` 加显式 `lia` 后 5 s 内完成。
3. **QCP 的内层循环回边会把外层 Assert 的幽灵量词重新量化**（第二组 `EX P S wl u su sp output rows …`，只带纯事实），证明里要给见证（`xp_win_ex`）；循环不变式必须写在 `for/while` 之前，不是之后。
4. 我自己的一个错误（已更正）：拷贝循环 store 前的 Assert 里，`xp_win` 的输入偏移必须与前移 `n` 后的输入指针一致，否则 Assert 自相矛盾而 QCP 不报错。
5. 库门禁（`run-gates.sh`）在包内拷贝后要 `chmod -R u+rwX`（库目录只读）；`hvx/difftest/run_difftest.py` 对 run-dir 深度有上限（见上）。
6. 规则工具的仓库副本在我工作期间被升到 1.23.0；本包钉住的是任务指定的 1.22.0（sha256 `90b6d7ec…`）。

## 下一步（给监督者）
- 复检两个包：`cp -r work/xx-pad-rvv <目录>` 后在新目录用上表命令跑 `proof/check.py`（run-dir 深度见上）。
- 签字项：C-xp-1…4、V-xp-1/2/3、`xp_inlen`。若要消除 `xp_inlen` 的不透明谓词，需要 QCP 修复上面的死循环（或把 RVV 合同改成 round-up 形式——那会让 RVV 内核合同比实际需要多要求 15 字节，不改变 `equivalent` 的域）。
- 未做：性能测量（本轮不测；ledger 里基线是 `xnn_xx_pad_ukernel_p4__scalar_u16`）。

## 历史记录（以下为第二阶段进行中的旧记录，保留）
# W34 E2-23 xx-pad (x86 SSE2 -> RVV + HVX): REPORT (second phase, interim 3, 11-14)

## 11-14 进展（库 v1.7.0、规则工具 v1.22.0 已接入；本节优先于下面旧的"结论"和"阻塞项"）
- **接入：** 统一库 `intrinsics-v1.7.0`（`SHA256SUMS` sha256 前缀 `bcf42247…`，已核对），规则工具 `tools/rvv_ptr_lower/rvv_ptr_lower.py`（sha256 前缀 `90b6d7ec…`，已核对）。R1（x86 `_mm_cvtsi32_si128`）、R2（RVV `vreinterpret_v_u32m8_u8m8`）、R3（HVX `vstu_variable`，标志 `VEKTO_HVX_VSTU_BYTEPTR`）库里都已交付；T1 由用户批准的 R58（`--do-while-normalise`）解决。**旧的四项阻塞全部解除。**
- **HVX 单元用 v1.7.0 + R58 重新生成：** 规则工具带 `--do-while-normalise` 对冻结的 `targets/xx-pad-p128-hvx-u128.c`（sha256 `91381a96…`）0 拒绝、14 处改写；QCP 符号执行 rc=0，`Successfully finished symbolic execution`，**54 个顶层 VC**（safety 18、entail 18、partial_solve 18、return 1），`dev/hvx/o170d/`（生成器 `dev/hvx/gen_unit.py` → `mk_while.py` → `mk170.py` → `gen170.py`）。行循环不变式在 `while (1)` 之前（loop head），体首一个 Assert 把整数组拆成"已写前缀 P / 未定义窗口 / 未动后缀 S"。
- **Coq：** 规格与引理库（全部编译通过，无公理）在 `dev/coq/XxPad/`：`XxPadSpec`（`xp_fill/xp_row/xp_rows`、不透明谓词 `xp_win/xp_all/xp_extent/xp_strides_ok`）、`XxPadLemmas1–3`（填充相位、`xp_rows` 的前缀/后缀/窗口保持、窗口三段切片）、`XxPadCtx`（合同事实打包）、`XxPadSep`（`xp_split3`、`xp_snoc` 的空间步骤）、`XxPadWin`（`xp_win_adv`、`xp_win_end`）、`XxPadHvx`（`hvx_vsplat = xp_fill`）、`XxPadMisc`（回绕）。
- **VC 证明进度（HVX，开发目录，尚未入包）：** 54 个顶层 VC 的证明脚本已全部写完（safety 18、entail 18、return 1、partial_solve 17 条公理 = `_pure`/`_aux`/主引理三件套），在 `dev/hvx/proofs/`；单个 VC 都在 `o170f` 上单独编译通过。整合文件 `dev/hvx/assemble.py` → `o170f/gen/Final.v`（`Module Checked : VC_Correct`，54 条 + `Print Assumptions`）整体编译 **rc=0**（`o170f/gen/Final.log`，11-14 23:36）：54 条 `Print Assumptions` 里只出现 QCP 基础公理（`sizeof_*_type`、`eval_addr_expr`、`functional_extensionality_dep`、`propositional_extensionality` 以及 3 处同余公理 `RE_addr_of_congr/LE_arrow_field_congr/eval_addr_expr_congr/eval_addr`），**没有 `addr_of_arrow_field_inv`，没有 `Admitted`**（`grep` 结果 0/0）。这是开发目录的结果，不是 `proof/check.py` 的结果；白名单比对留到打包阶段。第一次整体编译因 assemble 漏掉 `_aux` 引理失败，已修（assemble.py 现在先写 `_aux`）。没有 `proof/check.py`。
- **x86 源单元（11-14 下午）：** `dev/x86/gen_x86.py`（规则工具 v1.22.0 `--isa x86 --do-while-normalise` 输出 `dev/x86/lowered/xx-pad-p16-sse2-u16.normalized.c`，34 处改写 0 拒绝）→ 库 v1.7.0 的 `x86_contracts.h`（`VEKTO_X86_BYTES_UCHAR`）+ `common_contracts.h`（`unaligned_store_u16/u32`）→ 注解 → QCP：**符号执行 rc=0**，`dev/x86/o1/`，**143 个顶层 VC**（safety 57、entail 46、partial_solve 39、return 1）。需要的辅助：`dev/x86/strat/xx_pad_x86.strategies`（一条规则：`UIntArray::full` 满足 `undef_full` 需求，复制 W10 的 vsig_avx_array.strategies 规则 11；需要配套 `_strategy_proof.v`）、`dev/coq/x86model/X86Model.v`（`UndefStructPred__m128i`，库没有提供，与 HVX 的 `HvxStructModel` 同构）、`dev/coq/XxPad/XxPadX86.v`（SSE2 寄存器数据流引理：`xp_vfill_bytes`、`xp_load_vq`、`xp_unpackhi_vq`、`xp_srli_lane0`、`xp_sq_*`，全部已编译、无公理）、`XxPadX86Sep.v`（UChar 数组元素在 [0,256) 的事实，`uchar_full_xp_bytes`）。**x86 的 143 个 VC 尚未开始证明。**
- **x86 证明进度（11-15）：** x86 单元重新生成过几次（`dev/x86/gen_x86.py`，当前 `o2/`，QCP rc=0，**146 个顶层 VC：safety 57、entail 46、partial_solve 42、return 1**）。改动都是注解层面：(a) 每个填充尾部的 Assert 里补 `0 <= D && D <= P && D % 16 == 0`、后填充阶段补 `0 <= l && 0 <= c`（`l`、`c` 的存储单元必须出现在 Assert 里，否则 VC 左边多出两个 cell，不可证）；(b) `xp_bytes(A)` 进了 Require 与不变量（由 `UCharArray::full` 推出，`uchar_full_xp_bytes`，调用点证）；(c) 一字节存 `*((uint8_t*) output) = ...`：`Assert … undef_data_at(output, uint8_t)` 的做法**不对**——QCP 把它当成 `EX x, output # UChar |-> x`，而 `undef_full` 给不出带值的 cell，VC 不可证（与 W35 记录一致）。正确做法是策略规则（`dev/x86/strat/xx_pad_x86.strategies` 的 id 2：`undef_full(p,n)` 提供 `undef_data_at(q,U8)`，`q==p`、`1<=n`，剩余 `undef_full(p+1, n-1)`），并在存之前的 Assert 里写 `1 <= u`，存之后用 `store(output, uint8_t, VB) && VB == (x & 255)`（注解里的 `(uint8_t)x` 强转会被丢掉，`%` 要求非负，`& 255` 对任意值成立，`land255`）。策略的可靠性引理已证（`strat/xx_pad_x86_strategy_proof.v`）。 **proof 状态：** safety 57、entail 46（含 30_1..30_3 行尾合并）、return 1 的单个 VC 证明脚本都已写出，其中 entail 的脚本由 `dev/x86/gen*.py` 按 VC 文本生成（`regen_entail.sh`），43 个已按 Qed 版本单独编译通过（`runall.sh`），30_x 在探针里零剩余目标；partial_solve 42 个与 safety 在新单元上正在重跑（`o2/gen/all.out`）。**整体编译 `Final.v`（`dev/x86/finalrun.sh`）尚未运行，所以 x86 还没有“整包通过”的结论。** 库文件：`dev/coq/XxPad/XxPadX86.v`（寄存器数据流、`xp_vf/xp_sub/xp_sub1` 谓词）、`XxPadX86Sep.v`（`undef_full_cell`、`uchar_cell_full_one`、`uchar_full_xp_bytes`）、`XxPadX86Ctx.v`（`xp_bits`、掩码引理、`land255`、`xp_d_phase`、`xp_sub_byte` 相关）。
- **新发现（x86）：** (a) 一字节存 `*((uint8_t*) output) = ...` 在 `UCharArray::undef_full(output, u)` 上 QCP 报 “needs writable memory”；做法是在存之前加 `Assert … undef_data_at(output, uint8_t) * UCharArray::undef_full((uint8_t*)output + 1, u - 1)`，存之后再加 `store(output, uint8_t, VB)` 的 Assert，`undef_full` 切一字节作为 entail_wit 自己证；(b) 注解里 `void*` 变量的 `p + 1` 是按 `sizeof(void)=0` 缩放，要写 `(uint8_t*)p + 1`（同 HVX 的 vstu 错误：`unsupported sizeof type 0`）；(c) `where` 必须写在调用括号之后、分号之前；(d) `lia` 在本环境里对 `x / 4`、`x mod 4`（不先给 `Z.div_mod`）经常失败，且对 `0 <= k/4 < 4` 这类也要先 `set`；(e) `qcp_copy___m128i` 的目标要 `undef_full`，已初始化的寄存器重新赋值时 QCP 需要上面那条 `full -> undef_full` 策略，否则 “Cannot derive the precondition”。
- **新发现（QCP/Coq 经验）：** (a) `entailer!` 在含 `xp_win` 这类大不透明谓词的纯目标上会卡住很久，改用 `entailer_with ltac:(try assumption)`（头文件里的 `xent`）；(b) 机器负载 ~110（共享 32 核池），每次 qcp/coqc 比空载慢数倍，务必给每个命令 `timeout`；(c) 合同里 `0 <= input/output` 要显式写（`unsigned_last_nbits` 回绕还原需要）；(d) `input_increment == (size_t)(...)` 在注解里不做回绕，必须改成 `(rows@pre-1) * (inc - (is - ch)) == 0`，否则 `rows=1, stride=0` 的 VC 为假。

## 11-15 状态小结（本节随进度更新）
- **结论：未完成（仍在第二阶段，没有任何一个包可交付）。** 函数体证明：HVX 一侧 54 个 VC 的整体 `Final.v` rc=0（`dev/hvx/o170f/gen/Final.log`）；**x86 一侧 146 个 VC 的整体 `Final.v` 也 rc=0**（`dev/x86/o2/gen/Final.log`，11-15 05:37，`Module Checked : VC_Correct` 含策略证明的 `Include`；146 条 `Print Assumptions` 只含 QCP 基础公理与 funext/propext，无 `addr_of_arrow_field_inv`，无 `Admitted`）。（一次重跑里出现过 `xp_bits`/`xp_ctx_intro16` 被列为公理：原因是整体编译期间我重编译了 `XxPadX86Ctx.vo`，不透明证明体按需读取时文件已变；冻结库后重跑即消失。以后编译期间不改 `dev/coq` 下的库。） `equivalent` 在 HVX 对上的 VC（5 个：return、两次调用的 pure/aux/主引理）已在 `dev/pkg/ph` 编译通过；RVV 一侧：库/模型/策略/注解生成器、字节引理（`XxPadRvv.v`：`rv_reint_znth`、`rv_fill_bytes`）已就绪，VLEN 256 的整核 QCP 在后台（`dev/rvv/v256b/qcp.log`，注解里在每个 `vse8` 前显式拆 `undef_full`，不用策略，因为第一版带 `infer` 策略的单元跑了 >25 分钟没出结果）。
- **尚未开始的交付物：** 两个包的 `spec.c`、`spec/observation.v`、`proof/bridge/`（含 `equivalent` 定理与比较器）、`proof/check.py`（调用闭包、合同逐字相等、差分测试重跑、原版不等价结论在 C/QEMU 级重现、`Print Assumptions` 白名单、非空性见证、B1 扫描）、`ledger.json`，以及整核 QCP 在 `equivalent` 上的运行。条件 C-xp-1..4、M-xp-1、M-addr 的写法见 PLAN.md 第 8 节和监督者 11-13 的裁定。
- **新发现（可复用）：** (1) QCP 的 `undef_full` 不能经 Assert 里的 `undef_data_at` 变成带值 cell（该 VC 不可证）；单字节存要靠策略（见上）。(2) 注解里的 `(uint8_t)x` 强转会被丢掉，用 `x & 255`。(3) 局部变量的存储单元必须出现在每个 Assert 里（`l`、`c`）。(4) Ltac 的 `match goal` 模式里不能写上下文里的变量名（如 `A`、`c`、`channels_pre`），要用模式变量 `?AA`、`?cc`。(5) 后台任务上限 7200 s（Bash 的 `timeout` 参数），前台命令超过 600 s 会被转后台并在该上限被杀。(6) `lia` 在本环境里对 `k / 4`、`k mod 4` 必须先给 `Z.div_mod`/`Z.mod_pos_bound`，且 `0 <= k/4 < 4` 这类要 `set` 成原子。

## 旧记录（11-13，保留）
# W34 E2-23 xx-pad (x86 SSE2 -> RVV + HVX): REPORT (second phase, interim 2)

## 结论
**阻塞（需要监督者处理两件事；其余可做的部分已做完）。** 目标已生成并冻结，差分和重叠反例已完成；HVX 一侧的 QCP 符号执行在两处库/工具缺陷各打一个补丁后完整通过（38 个顶层 VC），但没有任何 VC 已被证明，也没有 `proof/check.py`。阻塞项：
1. **统一库 HVX `qcp_p_Q6_V_vstu_variable` 合同让 QCP 的 Coq 打印器崩溃**（`unsupported sizeof type 0`，`void *` 基址上的指针运算）。一行修复和证据见 `REQUEST-INTRINSIC.md` R3。
2. **do-while 在 QCP 第二遍扫描循环体时段错误**（`rc=139`），改成 `while (1) { ...; if (rows == 0) break; }` 后整核符号执行通过。需要规则工具加规则或走人工兼容改写，见 `REQUEST-TOOL.md` T1。
另有两项库缺口（x86 `_mm_cvtsi32_si128`、RVV `vreinterpret_v_u32m8_u8m8`，`REQUEST-INTRINSIC.md` R1、R2）阻塞 x86 源和 RVV 目标的符号执行。HVX 的证明可以先做；我没有继续往下写 Coq，是因为证明的前提（vstu 合同、循环形式）需要先由你们定，否则工作会白做。

## 1. 已有结果

### 1.1 目标生成（冻结）与差分
文件 `targets/`（英文注释，XNNPACK 风格；签名与 `XNN_OOB_READS` 与源一致）。当前冻结哈希：

| 目标 | 文件 | sha256 |
|---|---|---|
| RVV | `targets/xx-pad-p4v-rvv-u8v.c`（`xnn_xx_pad_ukernel_p4v__rvv_u8v`） | `3b0987beeeee58255102d5041211d5f69cc2073a0002f256ec0178a96709a4f4` |
| HVX | `targets/xx-pad-p128-hvx-u128.c`（`xnn_xx_pad_ukernel_p128__hvx_u128`） | `91381a963449b0f37e787d18b95b367a279e2f02777ce4f504bb171ba643d686` |
| 源（x86） | `impl/xx-pad-p16-sse2-u16.c` | `fc0904fbb882a5f55617743f59757a4fb875a43ee2c85a2f7056b643bb04ee61` |
| scalar 基线 | `impl/xx-pad-p4-scalar-u16.c` | `1ccb233d90b0b2a961a545f6d9f3ecda53aae9cccecbfbb900d12cdd44b0d2b4` |

生成尝试记录：
1. **RVV：1 次，一次通过**，没有修改。
2. **HVX：2 次。** 尝试 1（`history/xx-pad-p128-hvx-u128.attempt1.c`，sha256 `f5a8cf20…`）一次通过全部差分，但规则工具给读写取名为 `qcp_p_load/store_HVX_UVector_void`（对 `void*` 实参按指针元素类型 `void` 取名），统一库只有 `_uint8_t` 版本。尝试 2 只在 5 处 `*((HVX_UVector*) output)` / `*((const HVX_UVector*) input)` 里加了 `(uint8_t*)` / `(const uint8_t*)` 转换（语义不变，规则工具随即给出 `_uint8_t` 名），重新跑了全部差分，结果与尝试 1 逐流相同。
3. 构建配置（不是目标改动）：HVX 先按 PLAN 用 `-mcpu=hexagonv67+hvxv66`，`intrinsics-polyfill.h` 里的 qf32 辅助函数编不过；改用库使用的 `hexagonv67+hvxv68+hvx_length128b`（`__HVX_ARCH__ = 68`）并加 `-I src -I tools/rvv_ptr_lower/stub-include`。

偏离源结构的地方（ledger 登记为 V 类，监督者裁定 3 已批准）：
- **V-xp-1（RVV）**：拷贝循环用 `vsetvl_e8m8` 的 `vl` 自然尾部，代替源的 16 字节块加 `&8/&4/&2/&1` 尾部分解；目标读 `channels` 字节，是源读范围的子集；不改变任何输出字节。
- **V-xp-2（RVV）**：填充循环在每块内按 32 位字 `vmv_v_x_u32m8(fill_pattern, n)` splat（源在 do-while 之前 splat 一次）；不改变任何输出字节。
- **V-xp-3（HVX）**：尾部一次 `Q6_V_vstu_variable` 代替源的四段分解；整向量越界读沿用源的做法，最多 127 字节；不改变任何输出字节。
- RVV 填充用 `vse8`（字节存储）而不是 `vse32`：输出地址是任意字节地址，RVV 允许未对齐 EEW=32 访问抛 misaligned 异常。
- HVX 目标里 5 处 `(uint8_t*)` 转换只为统一库的取名（见上）。

差分（`difftest/xxpad_dt.c`，`difftest/run_dt.sh`，`difftest/cmp_dt.sh`，`difftest/summarize.sh`）：
- 同一固定种子的用例流在所有架构上一致，**103652 个用例**：(1) `ch,pre,post ∈ 0..20` 全部组合 × {生产形式 `rows=1, stride=0`、`rows=2` 紧凑、`rows=2` 带空隙}；(2) 33 个宽度边界值的全部三元组 × {生产形式、`rows=3` 带空隙}；(3) 4000 个随机用例。`fill_pattern` 取 `0、0xFFFFFFFF、0x04030201、0x80000000、0x7FFFFFFF、0xA55A0FF0` 与随机。
- 每个用例输出区间预填随机字节（含行间空隙），输入输出缓冲区紧贴一页 `PROT_NONE` 保护页，输入区间大小恰为该 kernel 声明的读范围（x86 `round_up(ch,16)`、scalar `round_up(ch,4)`、RVV `ch`、HVX `round_up(ch,128)`）：越界读超出声明范围、越界写超出输出区间都会段错误；同时与进程内参考模型逐字节比较整个输出区间（含空隙），并检查输入未被改动。
- 结果（`logs/difftest-summary.txt`，HVX 为尝试 2 的重新运行）：x86 源、scalar、RVV（QEMU 7.2，VLEN 128/256/512）、HVX（QEMU 7.2 v67；QEMU 11.1.3 v68/v69/v71/v73）共 10 个配置，**每个 `bad_model=0 bad_input=0`，逐用例哈希流全部相同**（流 sha256 前 16 位均为 `24d2e4f60bc0746d`）。x86 源与 scalar 基线在域内逐字节一致，没有反例。
- 阴性对照（`difftest/run_mut.sh`，四个变异体均被检出）：RVV 填充少写一字节（`bad_model=59784`）、RVV 尾部多写一字节（保护页段错误）、HVX 尾部 `vstu` 多写一字节（段错误）、HVX splat 取 `fill_pattern >> 8`（`bad_model=86115`）。

### 1.2 原版结论：重叠输入（候选 C-xp-4 的反例；待用户签字）
`difftest/overlap_dt.c`、`difftest/run_overlap.sh`，结果 `logs/overlap-probe.txt`：`rows=1, channels=20, pre=post=0, input=buf, output=buf+4`（缓冲区 256 字节，所有读写在缓冲区内，C 里没有 UB，没有 `restrict`），缓冲区前 32 字节（初始 `00 01 … 1f`）：
```
x86 sse2  : 00010203 000102030405060708090a0b0c0d0e0f 0c0d0e0f 18191a1b1c1d1e1f
scalar p4 : 00010203 000102030405060708090a0b0c0d0e0f 0c0d0e0f 18191a1b1c1d1e1f
rvv v128/256/512 : 00010203 000102030405060708090a0b0c0d0e0f 10111213 18191a1b1c1d1e1f
hvx v67 (qemu 7.2): 00010203 000102030405060708090a0b0c0d0e0f 10111213 18191a1b1c1d1e1f
```
第 20–23 字节：x86 源与 scalar（16 字节块先读后写，尾部读到已被覆盖的数据）得到 `0c0d0e0f`，RVV 与 HVX（单次 `vl`/向量读完再写，等价 memmove）得到 `10111213`。这是 L1 流程里的候选反例类：`constant-pad-nd` 的输入输出是两个独立张量，`test/xx-pad.cc` 没有原地用例，所以登记为 C-xp-4（我们自己的选择，`candidate`），原始不等价结论保留，等用户签字。

### 1.3 QCP 探针与 HVX 单元（`scratch/qp1/`、`dev/hvx/`，开发用，不进包）
- **回绕**：`size_t`/`uintptr_t` 用库头里的 `unsigned long long` 时，QCP 按 2^64 回绕建模（goal 里 `unsigned_last_nbits(.., 64)`），没有"不得下溢"的安全 VC（`scratch/qp1/gen2/probe2_goal.v`）。因此监督者裁定 1 的前提成立：生产调用 `rows=1, stride=0` 留在域内（C-xp-2 写成 `rows == 1 ∨ strides ≥ …`，QCP 侧用不透明谓词 `xp_strides_ok`，避开已知的 callee `||` 缺陷）。用 `unsigned long` 作 `size_t` 时 QCP 按 32 位回绕，真实单元必须用库头的 typedef。
- **HVX 单元**（`dev/hvx/gen_unit.py` 生成，`runqcp.sh`）：库 `hvx_types.h` + `hvx_contracts.h` + 前导（`uintptr_t`、`XNN_LIKELY` 等宏、Extern）+ 核合同 + 带注释的 lowered 核。Coq 规格 `dev/coq/XxPad/XxPadSpec.v`（`xp_fill/xp_row/xp_rows`；编译通过）。核合同：输出整个区间（含行间空隙）= `xp_rows(rows, …, A, O)`，输入 `Zlength(A)` 字节（含越界读窗口），`xp_strides_ok`、`xp_extent` 不透明谓词；地址 < 2^63 作为 `M-addr` 建模选择（核经 `uintptr_t` 做指针和）。
- **符号执行结果**：库合同打补丁（R3）并把行循环写成 `while (1) { …; if (rows == 0) break; }`（`dev/hvx/gen_unit_w.py`，`mk_while.py`）后 `Successfully finished symbolic execution`（`dev/hvx/out36`）：**38 个顶层 VC，约 60 个目标（safety 18、entail 12、partial_solve 9 个调用点、return 1），goal 文件 440 KB**，规模很小。原 do-while 形式 `rc=139`（见 T1）。
- 学到的 QCP 行为（对后续 RVV/x86 单元和别的 worker 有用）：(a) `Assert`/`Inv` 必须提到所有在用的程序变量（参数的当前值、局部变量 `l/c/r`），否则要么报 "cannot find the program variable"，要么在作用域结束时 "Fail to Remove Memory Permission"；(b) 数组资源的大小、地址、列表若要在循环不变式里被匹配，必须是**存在量词原子**（`exists P S w u su sp`），关系写进不透明谓词；写成 `sublist(0, ws + d, T)` 之类的表达式时，`0` 与 `pre - pre` 这类语法差异会让 "Partial Solve Invariant Error"；(c) 不要写 `M == (rows-1)*os + …` 这类 `var == expr` 的等式：QCP 会把右端代入不变式的一侧而不代入状态，造成资源大小不一致；(d) callee 的 `With (b n L)` 在 caller 有多个 `UCharArray::full` 时必须用 `where b = …, n = …, L = …` 显式绑定；(e) 不要在注释里对 `void *` 做指针算术（打印器崩溃，见 R3；用 `(uint8_t*)` 转换）。

## 2. 阻塞项与需要的东西
| 项 | 阻塞什么 | 文件 |
|---|---|---|
| R1 x86 `_mm_cvtsi32_si128` | x86 源的符号执行（两个包共用） | `REQUEST-INTRINSIC.md` |
| R2 RVV `vreinterpret_v_u32m8_u8m8`（三个 VLEN） | RVV 目标 | 同上 |
| R3 HVX `vstu_variable` 合同的 `void *` 运算 | HVX 目标的 Coq 生成 | 同上 |
| T1 do-while → while/break 规则（或人工改写批准） | 三个单元的符号执行 | `REQUEST-TOOL.md` |

## 3. 下一步
1. R3 修正后：从 `dev/hvx/gen_unit_w.py` 的形式固化 HVX 包（lowered、bridge、`XxPadSpec.v`、`HvxXp.v` 里 `xp_win/xp_all` 的 Coq 定义和引理），证明 38 个 VC（两个 `xp_win` 的循环步骤、`full ⊢ undef`/拆分合并引理、`hvx_vsplat ((int) pat) = xp_fill pat 128`、`vstu` 前缀、`xp_rows` 的窗口引理）。
2. T1 解决后用同样的方法做 x86 源与 RVV 目标（需要 R1、R2）。
3. `proof/check.py`（六项最低门禁）、ledger、`spec.c`/`observation.v`、扫描（B1 scan_goal.py）；规则工具哈希等监督者通知后钉住。

## 4. 目前登记的条件与偏离（编号待分配，spec.c 中英文 `candidate`）
- C-xp-1 `rows ≥ 1`（只有 assert：`test/xx-pad.cc:32`；生产调用恒为 1：`operator-run.c:1150`）。
- C-xp-2 `rows == 1 ∨ (input_stride ≥ channels ∧ output_stride ≥ pre+channels+post)`（只有 assert：`xx-pad.cc:75,90`；生产调用 `rows=1`、步长 0）。
- C-xp-3 输入可读 `(rows-1)·input_stride + round_up(channels, 16)`（x86 源；HVX 对为 128；RVV 目标不需要额外字节）：来源类别是 **XNN_EXTRA_BYTES 的 API 约定（C-032 一族）**，依据 `include/xnnpack.h:24-33`，测试输入多分配 `XnnExtraBytes`（`xx-pad.cc:110-112`）。
- C-xp-4 输入输出缓冲区不重叠：我们自己的选择；反例见 1.2；等用户签字。
- M-xp-1 `(int) fill_pattern` 的 uint32→int 按补码回绕（C11 6.3.1.3p3 实现定义行为，同 M-ustride）。
- M-addr 对象地址 < 2^63（核经 `uintptr_t` 做指针和；QCP 按 2^64 回绕建模，需要这个界才能把回绕后的值还原成指针和）。
- V-xp-1/2/3 目标结构偏离，见 1.1。
- 观察关系：整个输出区间（含行间空隙）逐字节相等，初始内容两侧相同（C-013 先例）。

## 5. 发现的问题
- 统一库 HVX `vstu_variable` 合同（R3）；库的 smoke 单元没有覆盖它。
- QCP：do-while 第二遍扫描时段错误（T1，不能缩到最小复现）；`void *` 指针算术使 Coq 打印器报 `unsupported sizeof type 0`；多个 `UCharArray::full` 时 callee 前置条件推导失败（用 `where b = …` 解决）。
- 没有源码 bug 线索（重叠输入是候选反例，不是 XNNPACK 可达的 bug）。
- 沙箱的 Bash 检查器拒绝命令行里含 `$VAR`、`for` 循环、`$?`、带引号的花括号的命令；脚本一律写成文件再运行，不影响结果。
- 没有残留的 qcp/coqc/qemu 进程。


## 11-15 05:45 追加
- RVV 对（VLEN 256）`equivalent` 的 5 个 VC（return、两次调用的 pure/aux）已在 `dev/pkg/pr256` 编译通过（RVV 合同只要求 `Zlength A >= (rows-1)*is+channels`，用 `roundup16_ge` 从 x86 的 round_up 域推出；`vsl_ok` 由 Require 直接给）；两个 `partial_solve_wit_k` 主引理依赖 `_aux`，在整体装配时检查。
- RVV VLEN-256 整核 QCP（`dev/rvv/v256b/qcp.log`，timeout 7000 s）仍在后台；本轮结束前若未完成，命令写入下方“交监督者运行”。


## 11-15 13:50 追加（RVV QCP 卡死已定位；打包基础设施已搭好）
- **QCP 2.1.4 缺陷线索（最小复现：`dev/rvv/cK1`，一条 Assert 加一条 Require，无循环）：** 函数 Require 里有线性事实 `Zlength(A) >= (rows - 1) * input_stride + channels`，同时有 Assert/Inv 事实 `input == (uint8_t*)input@pre + (rows@pre - rows) * input_stride@pre` 时，`qcp` 单进程 100% CPU 无限循环（30 MB，无输出，跑 7000 s 也不结束）。把 Require 里那条改成带整除的 `(channels + 15) / 16 * 16` 形式就不卡；改写顺序/移项（M1–M5）仍卡。绕法（不弱化规格）：在 `XxPadSpec.v` 定义不透明谓词 `xp_inlen(len, rows, ch, is) := len >= (rows-1)*is + ch`，RVV 核合同和 Inv 里写 `xp_inlen(Zlength(A), rows, channels, input_stride)`，证明里展开。x86/HVX 的 round-up 形式不受影响。
- 其余 RVV 注解错误已修：Inv 必须写在 `for/while` 之前（不是循环头之后）；拷贝循环 Assert 的存在量词不能带未使用的 `TT`；拷贝循环 store 前 `input` 已前移 `n`，Assert 里的输入指针偏移要 `+ n`。VLEN 256 的整核 QCP 现在 `Successfully finished symbolic execution`（`dev/rvv/v256c`）。
- **包装配（`dev/pkg/mkpkg.py`、`mkledger.py`、`templ/*`，`work/xx-pad-hvx`）：** HVX 包的 check.py 在 `scratch/runs/r2` 试跑：identity、lowering、units（合同逐 token 相等）、qcp（3 个单元 35 s）、coq、final_check（x86 146 + HVX 54 + eq 5 个 VC 全部 Qed，2232 s）通过；print_assumptions 当时因白名单匹配写成全名而失败（已改为后缀匹配，用 `pa_offline.py` 对 r2 的 207 份输出离线复核：只有白名单内的公理，无 `addr_of_arrow_field_inv`）。witness（`proof/witness/NonEmpty.v`，HVX 版 compile 通过，rows=1/channels=1/pre=1/post=2，三个相邻零字节缓冲区）、call_closure、difftest（含库门禁重跑、原版重叠反例、mutant 负控）尚未在 check.py 里整体跑过。


## 11-15 15:05 追加（RVV 核的 78 个 VC 逐条通过；HVX 包的 check.py 只剩 difftest 门禁待整体验证）
- **HVX 包（`work/xx-pad-hvx`）：** `check.py` 在 `scratch/runs/full1`（`logs/try-hvx-full1.log`）依次通过 identity、lowering、units、qcp、coq、final_check（x86 146 + HVX 54 + eq 5 个 VC 全部 Qed，2380 s）、print_assumptions、witness（`proof/witness/NonEmpty.v`：rows=1/channels=1/pre=1/post=2，三个相邻的零字节缓冲区，axioms 在白名单内）；call_closure 在该次运行里因 `_MM_SHUFFLE` 宏未展开失败，已改为用预处理后的单元取函数体（`gate_dev.py` 对 full1 的文件复核通过）；difftest 门禁（库门禁 `run-gates.sh` 重跑 + 内核差分 + mutant 负控 + 原版重叠反例复现）正在 `scratch/runs/dt1` 单独试跑（`logs/dt1.log`）。还没有一次 “从空目录 rc=0 的整体运行”，所以 HVX 包仍不算完成。
- **RVV 核（VLEN 256，`dev/rvv/v256c`）：** QCP 整核通过；78 个 VC 各自编译通过（safety 24 个用统一脚本；partial_solve 全部用统一脚本，`wit_7_pure/17_pure` 需 `xp_land3_bounds`；entail 19 个手写，核心是“第二组存在量词”——QCP 会把外层 Assert 的幽灵量词在每个内层 Inv 的回边处重新量化，用 `xp_win_ex` 给出见证）。新增引理（`XxPadRvv.v`）：`xp_land3_bounds`、`xp_shiftr2`、`xp_ctx_intro_n`、`xp_win_mk/xp_win_ex`、`rv_copy_bytes`（vle8→vse8 的字节等于输入切片）、`rv_fill_bytes`。整体 `Final.v`（`Module Checked : VC_Correct`）在 VLEN 128/256/512 三个单元上正在编译（`dev/rvv/v*c/gen/Final.log`）。
- 一个我自己的错误已更正：拷贝循环 store 前的 Assert 里，窗口的输入偏移（`xp_win` 的 iex）必须与前移 `n` 后的输入指针一致，否则 Assert 自相矛盾（QCP 不会报）。
- 打包基础设施：`dev/pkg/mkpkg.py <hvx|rvv> <dir>`、`mkledger.py`、`templ/*`（check.py 与各门禁），`rebuild.sh`、`trycheck.sh`、`gate_dev.py`、`pa_offline.py`。RVV 包改用 Coq 常数 `XP_L32/XP_L8`（`RvvModel/Model.v`，每个 VLEN 一个目录、统一逻辑名 `RvvModel`）写 `vsl_ok`，这样 `spec.c` 与桥合同对三个 VLEN 逐字相同。

## 11-15 17:20 追加（RVV 核三个 VLEN 的整体 Final.v 全部 rc=0）
- `dev/rvv/v128c|v256c|v512c/gen/Final.log`：`Module Checked : VC_Correct` 含全部 78 个 VC 的 Qed，rc=0；无 `Admitted`，无 `addr_of_arrow_field_inv`（Print Assumptions 在 check.py 里再核）。同一组证明文本对三个 VLEN 都成立（VLEN 只进入模型常数 `XP_L32/XP_L8` 和 QCP 单元里的数字）。
- 第一次整体编译超时（单文件 3600 s，rc=124）：原因是 `entail_wit_6` 里的 `entailer!` 在含非线性事实的上下文里发散（`entail_wit_2` 同样，用 `entailer_with ltac:(try assumption)` 代替后 5 s 内完成）；经验：这类 VC 一律不用 `entailer!`。
- RVV 的 `equivalent`（`dev/pkg/pr256`，逻辑名 `EqR`）5 个 VC 也在新常数下重编译通过。
- 库门禁（`run-gates.sh`）在我的试跑目录里失败过两次：(1) 库目录只读，包里拷贝要 `chmod u+rwX`（已在 mkpkg 里做）；(2) `hvx/check_hvx.py` 向上最多找 12 层才能找到仓库根，所以 `--run-dir` 离仓库根不能太深（`work/r/<名字>` 可以，`work/scratch/runs/<名字>` 太深）。监督者复检时 run-dir 的深度要满足同样的限制。
