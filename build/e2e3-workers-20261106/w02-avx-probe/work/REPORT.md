# W02 报告：x86 AVX shim probe（a）与 E3-22 正对照（b）

## 结论（审计后修补轮，2026-11-09，包 `work/e3-22-v3`）
**完成（等价成立，无反例）：用仓库规则工具 v1.13（vendored、sha 钉住）重新生成，从空目录 `proof/check.py --jobs 32` 得到 rc=0；待监督者复检和下列"待审核项（v3）"。** 旧包 `work/e3-22`（私有工具 `1.6.0+R24+R25-PROPOSED`）保留不动，作废，不再作为证据。

### v3 最终命令与结果
- 命令（在 `env-exec.sh` 环境下，外层 `timeout 14000`）：`cd work/e3-22-v3 && python3 proof/check.py --jobs 32 --run-dir work/runs/v3-official-1`（空目录，无 `--update*`）。脚本 `e3-22-v3/dev/run_official.sh`，日志 `work/logs/v3_official.log`（末行 `rc 0`），状态 `work/runs/v3-official-1/status.json`。
- `status.json` 记录完整命令行（`command_line`），`passed: true`，`parallel_jobs: 32`，`missing_items: []`。十一个门禁全 true：identity、lowering、unit、qcp_goals_match_lowered、contracts_match、b1_scan、compile、print_assumptions、intrinsic_difftest、call_closure、nonemptiness_witness。无 OOM，结束后无残留 coqc/qcp。
- 这次运行之前，先用 `dev/run_lowered.sh`（`dev/mk_lowered.py`，开发用）生成 `proof/lowered/{avx,neon,bridge}`（规则工具输出、注解单元、QCP goal 的参考副本；`logs/v3_dev_lowered.log` rc=0）。正式运行用**未改动**的 `check.py`，它只比对，不写入。
- 最低要求逐项：
  1. 合同相等：`contracts_match` 把 `proof/bridge/bridge.c` 里两个 kernel 的合同（带函数名与签名，空白归一化后整体相等）与证明函数体时用的合同比较，`status.json` 里列出 `xnn_f32_vlrelu_ukernel__avx_u16`、`xnn_f32_vlrelu_ukernel__neon_u8`。
  2. 差分测试在 `check.py` 里重跑（`difftest-avx`、`difftest-neon` 两个任务），重新生成 Coq 数据并编译；AVX 38207 例、NEON 32400 例，0 失败，数量与 ledger 比对。
  3. 原始不等价结论：**不适用**，本命题成立，没有反例。
  4. 无 `--update*`；命令行在 `status.json`。
  5. 工具：仓库 `tools/rvv_ptr_lower` v1.13（`rvv_ptr_lower 1.13.0`），vendored 在 `e3-22-v3/tools-vendor/rvv_ptr_lower/`，sha256 `6c617159…f68d13`（`config-neon-xc.json` `df022550…fab7`，`config.json` `40a20251…ab69`），ledger 与 `check.py` 都核对。注意：仓库工作区现在的 `rvv_ptr_lower.py` 已是 v1.14（sha `6c77a19e…`，新增 R43–R46），我用的是 v1.13，包内固定，不随仓库变动。
  6. 带函数体的辅助函数当合同用：本包没有（intrinsic 合同无函数体，kernel 不调用 `unaligned_store_*` 一类函数）。
- B1 扫描（`proof/lib/scan_goal.py`，与 w18 `tools/scan_goal.py` 同一份，`check.py` 对三个 goal 都运行并要求 0）：`python3 proof/lib/scan_goal.py <flat_goal.v>`；结果 AVX 401 个 VC、1405 个 LHS 原子，0 个重复地址 LHS；NEON 162/409，0；bridge 8/27，0。
- `Print Assumptions`：对三个程序的全部义务按白名单检查；`addr_of_arrow_field_inv` 未出现。白名单项含 `CNotation.rvalue_expr_equiv`（见待审核）。
- 非空性见证：AVX、NEON、`equivalent` 的 Require 各有一组具体输入（地址泛化为存在量词 `ps`），都在 coqc 中通过。
- 规则工具输出：AVX `--isa x86`（X-C，默认 config，直接作用于**原版源码**）45 次改写，0 拒绝；NEON `--isa neon --preprocessed --config config-neon-xc.json`（shim 预处理单元）98 次改写，0 拒绝。没有手改源码，没有自写改写脚本，没有 manual-rewrites。

### "不覆盖原地调用"（`[VEKTO-C-018]`）
`spec.c` 带 `/* [VEKTO-C-018] ... */` 标记：本命题**不覆盖原地调用**（`output` 与 `input`，或两个输出彼此别名）。Require 把 input、两个输出写成分离合取的独立资源，别名输入不满足前置条件。XNNPACK 是否允许原地执行没有在这里判定。

### v3 相对旧包的变更
- **AVX 一侧改走 v1.13 的非预处理 `--isa x86`**：先试 `--isa x86 --preprocessed`，被拒（`STATIC`：函数局部 `static const int32_t mask_table[14]` 传给 `_mm256_loadu_si256`，预处理单元里没有系统头位置，`_mm*` 一律无法确认；README 的 R17 一行已说明这是已知局限，`runs/dev-lowered` 的早期日志与 `dev/out/avx/lower.log`）。改用非预处理路线后，R17 通过 AST 确认 `_mm256_loadu_si256` 来自系统头文件，工具直接产出 `qcpo_*` X-C 形式。工具输出之后，用 shim 头（只含向量类型）展平给 QCP；展平结果与旧包 AVX 证明所用的 `flat.c` **逐字节相同**，因此 AVX 的 QCP goal、策略和全部 chunk 证明不需要重做（门禁 `qcp_goals_match_lowered` 仍然重新生成并比对）。
- `check.py`：AVX 前端改成上述路线；x86 展平命令加 `-mavx -I shim -I XNNPACK`；`mkledger.py`（开发用）的 XNNPACK 头文件清单改成工具实际解析的真头（51 个，ledger `xnnpack_headers`，identity 门禁核对 sha）。
- 补充修复：见证里 `vm_compute` 在含 `unsigned_last_nbits` 的卡住目标上挂住（wit_38 起），`genvc.py` 在该行前加 `lazymatch` 守卫，不改变任何规格；30 个 AVX chunk 全部通过。
- 重试：早先的 dev 运行 `runs/dev-lowered` 在 AVX 预处理路线上被工具拒绝（上面的 STATIC）；之后 chunk c016/c023/c021/c022 与 mul 差分测试操作数顺序（改用内联汇编固定 `vmulps`/`fmul` 顺序）各重试过一次；见证因 ZS、地址界、`0<=n`、sepcon 嵌套、evar、`lia` 重试若干次。最终只有 `v3-official-1` 一次正式运行，一次通过。

### 待审核项（v3，监督者预审后交用户）
1. **`[VEKTO-C-候选]` `batch/4 + 3`**：输入需要 `batch/4 + 3` 个可读 float（NEON u8 是 `XNN_OOB_READS`，尾部整向量加载越过 batch/4 个元素最多 3 个）。依据与原始事实同下面旧节；原版域只需 batch/4，没有缩小其他输入域。
2. **白名单项 `CNotation.rvalue_expr_equiv`**：QCP C 模型里的未解释关系 Parameter，出现在 AVX 63 个义务里，`eval_addr_expr_congr` 等同现；`STANDARD` 白名单里已有，本包原样使用。
3. **shim 桩**（`proof/lib/shim*/include/src/xnnpack/{common,microparams,vunary}.h`）：只用于工具之后的展平（AVX）和 NEON 预处理。内容：`XNN_OOB_READS` 为空、`XNN_UNLIKELY(c)` 为 `(c)`、`struct xnn_f32_lrelu_params { struct { float slope; } scalar; }`（布局与 XNNPACK `microparams.h` 相同）。ledger `shim_stubs` 记录桩与 XNNPACK 原头的 sha256；AVX 的工具解析用的是真头，不是桩。AVX shim 的 `immintrin.h` 只有向量类型（`struct { unsigned int s[N]; }`，lane 为 IEEE 位型）。
4. **vmulps/fmul 操作数顺序**：NaN 传播取决于第一源操作数，模型取 x（输入）为第一操作数；差分测试用内联汇编固定 `vmulps`/`fmul` 的操作数顺序来对照。编译器是否保持 `_mm256_mul_ps`/`vmulq_f32` 的操作数顺序不由本证明保证（只影响 NaN 载荷/符号，观察关系把所有 NaN 视为相等，所以对结论没有影响，但模型函数 `avx_mul`/`neon_mul` 的 NaN 分支依赖它）。
5. **witness 的 `ps`**：`&(params->scalar.slope)` 的地址对 QCP 不透明，见证里用存在量词 `ps`，不是具体地址。
6. 合同库里有未被 kernel 使用的 sqrt lane 函数（`sqrt_list` 差分数据仍在 ledger 的 cases 里，是上一个包的残留命名）；不影响结论，不属于调用闭包。

### 发现（v3）
- 规则工具的 `--preprocessed` x86 单元对"函数局部 `static const` 表传给 `_mm*`"一律拒绝（R17 在预处理单元里无法确认 `_mm*` 来自系统头）。仓库现在的 v1.14 有 R45（函数局部 `static const` 表提升到文件级），但只覆盖 float/double 表，不含本 kernel 的 int32 表。这里不需要新规则，因为非预处理路线可用；只是记录，供监督者决定是否扩展预处理路线。
- 机器上 `sleep` 超过约 100 s 的 Bash 调用会被终止（exit 143），后台任务不受影响。

---

## 以下是旧包 `work/e3-22` 的报告（已作废，保留作历史）
**(a) 完成；(b) 旧包 rc=0，但用的是私有工具，不再作为证据。**
- (a) `f32-vabs-avx-v2` 从空目录 `proof/check.py` rc=0（run r9，`logs/check_r9.log`，七个门禁全 true）。
- (b) E3-22：`f32-vlrelu-neon-u8.c`（AArch64 NEON）与 `f32-vlrelu-avx-u16.c`（x86 AVX）两个**原版**整 kernel 的等价性，在 v2 包 `work/e3-22` 里从**空目录**运行 `proof/check.py` 得到 **rc=0**（run r3，`logs/e3_check_r3.log`，`runs-e3/r3/status.json`，七个门禁全 true）。没有反例：输出在"数值相等或同为 NaN"下相关。
- 附带一个候选条件和六项待审核项（见下），审核前请按"有条件完成"对待。

## E3-22 最终命令与结果
- 命令：`cd work/e3-22 && python3 proof/check.py --jobs 32 --run-dir work/runs-e3/r3`（`r3` 为空目录；经 `dev/scratch/runcheck.sh r3` 在 `env-exec.sh` 环境下运行，外层 `timeout 20000`）。
- 退出码：**0**。日志：`work/logs/e3_check_r3.log`；状态：`work/runs-e3/r3/status.json`（`passed: true`；identity、environment_and_library、qcp_goals_match_lowered、call_closure、proofs_compiled、final_check_module_and_assumptions、nonemptiness_witness 全 true）。
- 耗时（机器负载 245–300 下）：规则工具 21 s，QCP 506 s，96 个自动 chunk 各 224–1110 s（最长 c27，32 并行），手证 `both_manual` 477 s，`FinalCheck`（615 个字段 = 577 自动 + 38 手证，`Print Assumptions` 对白名单）470 s，Witness 8 s。无 OOM。
- 差分测试（`difftest/result.json`）：AVX 5511 例、NEON 6960 例，0 失败；含 `hw_avx_vs_neon_LRELU` 841 例（两种真实指令的整 lane 结果对比），其中 19 例位型不同但按观察关系相关（NaN 载荷/符号不同）。

## 包内容与修改清单（`work/e3-22`）
- `impl/`：两个原版逐字节拷贝（sha256：neon-u8 `85855d06…4578f`，avx-u16 `a521a2d6…713c8`，完整值见 `ledger.json`；XNNPACK `867d5a34`）。**无手改源码，无 manual-rewrites。**
- `spec.c`：只含 `equivalent`。输入域=XNNPACK 前置条件（batch≠0、batch%4==0、非空指针、两个输出各 batch/4 个可写 float、slope 可读），三个缓冲区用分离合取表达不相交。后置：存在 R1、R2 使 `outputs_related(R1,R2)`，输入与 slope 不变。
- `spec/observation.v`：`same_value a b := fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b)`；`outputs_related := Forall2 same_value`（+0 与 −0 相等；NaN 只观察是否 NaN，不观察符号/载荷）。
- **规则工具**：仓库 `tools/rvv_ptr_lower` 1.6.0 的工作副本，ledger 标注 `1.6.0+R24+R25-PROPOSED`：阶段 1 对 AVX 源码 `--isa x86`（R17 等）；阶段 2 对 spec.c 的预处理单元用本地 profile `--isa x86neon`，用到 R21、R24、R25。**R24、R25、`x86neon` 均未获批准。**
- **合同库**（每 ISA 一个共享库）：`shim/include/immintrin.h`（`gen_immintrin.py` 生成）与 `arm_neon.h`（`gen_arm_neon.py`）。合同为函数式：输出 lane = 具名 Coq 函数（`avx_mul`、`avx_blendv`、`lrelu_lane`、`neon_mul`、`neon_clt`、`neon_f2i`、`neon_bsl`、`neon_lrelu_lane` 等）作用于输入 lane，无函数体。具名函数对真机 AVX、qemu-aarch64 NEON 做差分测试作为忠实性证据（上节数字）。`shim/include/src/xnnpack/*.h` 是 XNNPACK 头的最小桩。`trivial_forwarding_wrappers` 为空（本 kernel 不需要）。
- **Coq 模型/证明**：`proof/coq/AvxShim/`（`AvxModel.v`、`NeonModel.v`、`AvxArray.v`、`AvxLoop.v`、`MaskAddr.v`、`AvxAuto.v` 等）、`proof/bridge/LreluBridge.v`、`LreluNan.v`、`proof/coq/Unit/both_manual.v`（38 条手证 VC）。
- **静态表 `mask_table[14]`**（AVX kernel 的函数局部 `static const int32_t`）：不进 spec.c 的 Require；check.py 比对 `impl/` 中初始化式与 `AvxModel.v` 的 `mask_tbl`。表地址算术只靠指针有效性推出（`MaskAddr.v`：`mask_table_valid`、`mask_addr_eq(_b)`），**无公理**。
- 禁用检查：包内证明文件无 `Admitted`/`Parameter`/新 `Axiom`。`proof/lowered/both_exp_goal.v` 里有 QCP 生成的 `Axiom proof_of_..._safety_wit_N`（QCP 目标文件自带的占位）；`FinalCheck` 里的 `VC_Correct` 实例用本包自己证明的引理，`Print Assumptions` 只出现白名单公理，门禁通过。
- 本轮对 `AvxAuto.v`、`check.py` 的改动：`LaneLoop` 去 Section；`both_manual` 去掉 Abort 桩；witness 把 `params->scalar.slope` 地址泛化为 `ps`；`AvxAuto` 移入 `late_libs`（最后编译）；`vc_auto` 重写（见"性能"）。

## 新增条件（候选，等监督者审核）
- `[VEKTO-C-候选]` **输入需要 `batch/4 + 3` 个可读 float**（原版域只需 batch/4）。依据：NEON u8 kernel 声明为 `XNN_OOB_READS`，尾部 `vld1q_f32(input)` 整向量加载，最多越过 batch/4 个元素 3 个 float；XNNPACK 对 OOB_READS kernel 的约定是调用方保证其后内存可读，多读的 lane 被丢弃。没有此条件 NEON 一侧的访存本身就未定义，没有有意义的等价命题。AVX 一侧只需 batch/4（掩码加载），用同一个更大的数组也成立。没有缩小其他输入域，没有放宽观察关系。原始事实保留在此：对恰好 batch/4 个 float 的输入，NEON 版读越界（按 XNN_OOB_READS 约定允许，但不是本命题所能证的内存安全）。

## NaN 规则（已写进模型）
- x86 `VMULPS`：任一为 NaN 时取第一个 NaN 操作数（静默化），否则第二个；inf×0 → 0xFFC00000。
- AArch64 `FMUL`（DN=0）：顺序 sNaN op1、sNaN op2、qNaN op1、qNaN op2；inf×0 → 0x7FC00000。
- 两个 kernel 的 lane 都化简为 `if bits x > 2^31−1 then mul x c else x`（负 NaN、−0 也走乘法分支）；NEON 对位型做有符号比较 `vcltq_s32`，AVX 用 `blendv` 取符号位，结果一致。桥接引理 `fp32_isNaN (fp32_of_bits z) ↔ nan_bits z` 已证。白名单里 Flocq/Reals 的标准库公理由此引入。

## 环境前提（`ledger.json`）
x86：MXCSR RNE、DAZ/FTZ 关（硬件默认 0x1F80；difftest 实测 8064），仅 AVX；AArch64：`FPCR.RMode=RN`、`FZ=0`、`DN=0`（qemu 实测 FPCR 0）。RVV/HVX 不涉及。

## 调试与重试记录（E3-22）
| 运行 | 结果 |
|---|---|
| e3 r1（`logs/e3_check_r1.log`） | 失败：禁用文本检查误报；已改判定范围 |
| e3 r2（`logs/e3_check_r2.log`） | 被监督者停止：chunk 过慢；之后诊断为下述性能问题 |
| 诊断（`logs/e3_diag_chunks*.log`、`logs/vm*`） | 156 个自动 VC 失败 → 31 → 0 |
| VC 67–73 重测（`logs/vm3_run.log`） | 2604 s 超时（`÷` 与 `Z.shiftr` 不同形，`cancel` 不认）；加 `vc_lits` 后 `logs/vm4_run.log`：7 条各 68–69 s 通过 |
| **e3 r3**（`logs/e3_check_r3.log`） | **rc=0** |

性能与失败原因（均在 `AvxAuto.v` 修复，无弱化规格）：
1. `csimpl` 放在 `entailer!` 之前，在大目标上不返回（>17 分钟）；改成先 `entailer!`，残余小目标上再 `csimpl; cancel`。
2. 缺 4-lane 窗口展开：新增 `float_full_open4`/`float_seg_open4` 并进入 `vc_open_in`。
3. 掩码表地址 VC（AVX 53–59）：`prop_apply (mask_table_valid …)` + `mask_addr_eq_b`。
4. `vmask` 类 VC（67–73）：两边是 `avx_prefix_mask j (28 ÷ 4)` 与 `avx_prefix_mask j (Z.shiftr 28 2)`；`lia` 不会处理 `÷`（`Z.quot`），`vc_tbl` 静默不触发；改用引理 `avx_int_lane_tbl_c`（带 `vm_compute` 见证）；残余用 `vc_lits`（字面量上的 `Z.quot`/`Z.shiftr` 用 `vm_compute` 求值后 `replace … by reflexivity`）再 `cancel`。
5. `intros; pre_process; subst` 在各分支间共享，重 VC 由 650–1800 s 降到 360–510 s（wit_14：361 s，wit_17：513 s）。

## 发现（QCP/环境）
- **QCP `csimpl` 在含大量 `fp32_bits_equal` 假设的目标上近乎不终止**；`entailer!` 之后再 `csimpl` 很快。
- `lia` 处理不了 `Z.quot`，即便是字面量（`1 <= 28 ÷ 4 <= 7` 失败）。
- QCP 对被调函数 Require 里纯 `||` 的调用点 VC 不完整（NEON `qcp_vst1_lane_f32` 的 Require 因此写成 `0 <= lane && lane < 2`）。
- 按值向量实参需要 `where a=&v`；嵌套调用结果不能直接绑定（R25 的动机）；未引用的 `static inline`（含 struct 局部变量）使 QCP 前端失败（R20）。
- **R24 实测（监督者要求）**：把 `xnn_storeu_f32` 做成无函数体合同、按值向量参数，调用点仍残留 8 个 `|->_`（陈旧 undef 所有权，可令 VC 空洞成立），与有函数体相同；按 const 指针传参残留 0。结论：平凡转发 wrapper 进合同库**不能**消除该问题，R24 仍需要（`xnn_store_tail_f32` 带掩码，也不是平凡转发）。详见 `probe/m1/`。
- 机器负载 245–300，Coq 运行慢；Coq 进程在每个 Bash 调用的 PID 命名空间里互不可见，`pkill -f` 会杀掉自身 shell。

## 待审核项（监督者预审后交用户）
1. 规则 **R24**（按值向量形参 → const 指针，调用点实参改 `&var`；依据：按值参数是调用点值的拷贝，函数内只读，局部变量地址不另作他用；遇转发/非变量实参拒绝）。
2. 规则 **R25**（仅 NEON：向量类型调用实参里的嵌套调用提升为命名临时变量，从左到右、最内层先；被提升调用只读，求值顺序无关；写堆、间接调用、条件里有赋值时拒绝）。
3. 本地 profile **`--isa x86neon`**。
4. 白名单项 **`CNotation.rvalue_expr_equiv`**（QCP C 模型里的未解释关系 Parameter，出现在 47 条义务里，与已列的 `eval_addr_expr_congr` 等同现；vabs 包也需要）。
5. `shim/include/src/xnnpack/*.h` 桩。
6. 候选条件 `batch/4+3`。
- 规则测试 `rule_tests.py`：52/54，失败的 2 个是 R22 用例（本副本中 R24 代替 R22；R24 被否决则自动恢复）。

## 局限
- 部分正确性，以 QCP 的 C/合同模型为基础（QCP VC 的可靠性与白名单里的 QCP 参数是可信基）；不是对硅片的证明。
- intrinsic 的 Coq 模型函数只由差分测试验证忠实性，不是证明。
- `dev/` 是开发 scratch，不属于包的审计面（`ledger.json` 不引用）。

## 下一步
- 监督者复检：从新空目录运行 `python3 proof/check.py --jobs 32 --run-dir <空目录>`（负载高时 1.5–2 小时）。
- 裁定 R24/R25/`x86neon`/`rvalue_expr_equiv`/`batch/4+3`。
- 把"entailer! 先于 csimpl"与 `vc_lits` 并入公共自动化，供后续跨 ISA 包复用。
