# W07 E2 qs8-vprelu（AVX2 → RVV）报告

## 结论

**完成（待监督者复检）：** 从空 `run/` 运行 `python3 proof/check.py`，rc=0，9 个阶段全部 PASS（identity、lowering、coq_core、difftest、rvv_vc、closure、avx2_vc、bridge、witness）。AVX2 内核（`impl/qs8-vprelu-avx2-u16.c`，原版逐字节）与 RVV 目标内核（`target/qs8-vprelu-rvv-u1v.c`）在 QCP 中各自证明了函数规格，bridge 证明 `spec.c::equivalent`：同样的输入域下两侧输出的 int8 字节逐字节相等；非空性见证通过。没有反例、没有 manual-rewrites、没有新增公理。HVX 本轮不做（见 HVX 一节）。

## pkg-v3（监督者 11-09 13:40Z 要求补门禁最低要求）——状态：改动已完成，完整复验未完成（环境限制）

**结论：未完成。** 门禁代码与各项单元测试已就绪，但"从空目录跑完整 `check.py --jobs 32 --run-dir <空目录>` 得到 rc=0"没有拿到：完整运行需要约 3.5 h，而本会话后台任务的最长时限是 7200 s，第一次尝试在 08:11 被时限杀掉（`rvv_vc` 阶段内，`rvv{128,256,512}` 的 `Checked.v` 编译已跑了约 1 h 47 min，此前 11-09 的完整运行里整个 `rvv_vc` 约 1 h，这次明显更慢，原因未查，疑似机器争用，我没有验证）。工具说明"已是最长时限就不要重启"，所以我没有重启，也没有用脱离会话的方式绕过。结果：没有 B1 扫描、没有 `passed=true` 的 status.json，旧包的 rc=0（`logs/check-full4.log`）仍然是最近一次完整通过，但那是旧包。

**需要监督者裁定：** (a) 允许更长的后台时限，或由监督者在不受 2 h 限制的环境里直接运行下面的命令；(b) 或者同意把 check.py 的独立阶段并行化（`rvv_vc` 与 `avx2_vc` 可同时跑），但 `avx2_vc` 自身（QCP 约 89 min + 最长 Part 约 55 min）仍超过 2 h，所以并行化也装不进 2 h。

**交付目录：** `work/pkg-v3/`（`work/pkg-v3-moved/` 是它的逐字节拷贝，用于"可搬动"验证；`work/rv3-full/` 是被杀掉的那次运行，状态 `running`，不是结果）。运行命令：
`/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir <空目录>`（在包目录或任何位置均可，无 `--update*` 选项；预计 3.5 h，`timeout` 给 14400 以上）。

**pkg-v3 相对旧包的改动（证明与原版源码均未动）：**
1. 合同逐字相等（规则 1）：新阶段 `contract_eq`。对 AVX2 单元、RVV 三个 VLEN 的单元和 bridge 单元（均为预处理后的 `flat.c`）取"函数名 + 签名 + `/*@ With … */`"整段，按 token 比较（只忽略空白）；bridge 一侧必须是以 `;` 结尾的带合同原型，单元一侧必须是带 `{` 的定义；检查各单元都 `Import PreluSpec.PreluSpec`；`spec.c` 不声明 kernel；并检查被证 AVX2 程序去掉注释后与工具输出 token 相同。小测试（`dev/test_ceq.py`）：基线为真，4 个变异（Require 改动、RVV 域缩小、参数名不同、签名差 `restrict`）均被拒。为使两边逐字相同，`proof/bridge/bridge.c` 里 RVV 原型加了 `restrict`，RVV 合同里 `9223372036854775807` 改成与被证单元相同的 `INT64_MAX`；AVX2 原型保持无 `restrict`（AVX2 单元的预处理会把 `restrict` 去掉）。带 `restrict` 的 bridge+witness 做过一次部分运行并通过；最终的"AVX2 无、RVV 有 restrict"形式只在 `contract_eq` 的小测试里验证过，bridge 阶段要在完整运行中再跑。
2. difftest 重跑（规则 2）：保持。
3. 原版反例（规则 3）：不适用；`ledger.json` 的 `main_result.original_inequivalence` = "not applicable: no inequivalence"，`status.json` 里同样写出。
4. 命令行与开关（规则 4）：`--run-dir` 必填，必须不存在或为空，且在包外；`status.json` 写完整命令行、包树哈希、ledger/check.py/工具哈希、阶段结果、`passed`、`partial`；带 `--only` 的运行 `passed=false` 且 rc=2（部分运行已验证）；任何 `--update*` 参数直接拒绝。
5. 工具（规则 5）：包内 `tool/rvv_ptr_lower` 换成仓库批准的 v1.14.0，sha256 `6c77a19e228a2aa81c48b4f7a8b389049a0a22391b25d9390ef63ff90e5fedd3`，写入 ledger 的 `tool.approved_sha256`，identity 阶段核对。v1.14 与 v1.13 对同样输入的 `.c/.h` 输出逐字节相同，只差版本串，所以没有重证；`proof/lowered/` 已用 v1.14 输出刷新。lowering 阶段现在对 RVV 输出与已提交文件不等也判失败（以前只记录）。
6. 带 C 函数体的辅助函数（规则 6）：这里指工具生成的指针形式 wrapper（宏）和 `qcp_p_copy_*`/`qcp_copy_*`。新增 `difftest/wrapper_exec`：把工具降级后的 kernel 连同工具自己的 wrapper 头文件编译，与原 kernel 在随机输入下逐字节比较（x86 本机、带 `-DQCP_XC_ALIASCHECK`；RVV 在 qemu 7.2 和 11.1.3、VLEN 128/256/512 上），并检查 kernel 之外没有越界写。部分运行中 0 失败；对降级代码做变异（`max_ps` 改 `min_ps`）会得到 1340/2000 失败，说明测试有分辨力。closure 阶段另外机械检查：每个被 kernel 调用的 wrapper 都是"按形参原顺序转发给同名 intrinsic"，没有常量、转换、调换；5 个变异均被拒。
7. 可搬动：包内不再有写死包路径的脚本（删掉了 `difftest/{build,run_native,run_rvv,env}.sh` 与 `bin/`）；所有 Coq 路径用绝对路径；结果全部写进 `--run-dir`。外部依赖只有绝对路径的 QCP 环境与 zig/qemu 工具。

**已经跑过的部分运行（在 pkg-v3，`--only`，rc=2）：** identity、lowering、closure、coq_core、difftest（含 wrapper_exec）、bridge、witness 全 PASS。尚未在 pkg-v3 上跑的阶段：`rvv_vc`、`avx2_vc`、完整的 `contract_eq`（它们需要整核运行产物），所以上述 v3 门禁在真实产物上的完整结果仍缺。

**下一步：** 取得足够长的运行时限后，对 `pkg-v3-moved`（或 `pkg-v3`）从空目录跑上面的命令，期望 `status.json` 中 `passed=true`；然后做 B1 扫描（`dev/b1scan.sh` 改指向新 run-dir）并更新本报告。

## 最终命令与结果（旧包，11-09 05:31，pkg 根目录的原包）

- 命令：`/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py`（由 `dev/runfull.sh check-full4` 包装：`timeout 21000`），工作目录 `work/`，check.py 先删除并重建 `run/`。
- **rc=0**，日志 `logs/check-full4.log`（末尾 `rc=0`，9 阶段 PASS 的 JSON）。各阶段日志在 `run/logs/*`：`rvv{128,256,512}.log/.checked.log`、`avx2.qcp.log`、`avx2.part00..31.log`、`avx2.checked.log`、`bridge.log`、`bridge.checked.log`、`witness.log`、`difftest_{rvv,x86}.log`。
- 墙钟约 3 h 33 min（11-09 01:58 → 05:31）：rvv_vc 约 1 h；avx2_vc 中整核 QCP 符号执行 02:58 → 04:27（约 89 min，`timeout 7200` 内完成，未超限）；32 个 Part 并行，最慢的 `Part17`（含 `entail_wit_9`）约 55 min，其余 Part ≤ 15 min。`--jobs 32` 未改，没有 OOM，没有被杀。各进程内存我没有逐个测量。
- 说明：全量运行结束后，我又跑了一次 `--only identity` 核对 ledger 解析，所以当前 `run/result.json` 只含 identity；全量结果以 `logs/check-full4.log` 为准。全量运行时 result.json 的要点：
  - rvv_vc：VLEN 128/256/512 各 137 个 VC，全部有证明，无白名单外公理。
  - avx2_vc：380 个 VC，380 份 `Print Assumptions` 报告（与 VC 数相等），32 个 Part，无白名单外公理。
  - bridge：15 个 VC（9 个手证），无白名单外公理；witness：无白名单外公理。
  - difftest：RVV 17 个具名 lane 函数 × 576 例，0 失败；x86 27 个具名 lane 函数 × 500 例（本机 AVX2 真指令），0 失败。
- 整核 QCP 开发期历史（规模参考）：pa12（380 VC）3822 s；pa14 在 `timeout 7200` 下 rc=124 超时，输出为空；pa15（最终的 cut/事实标注）4588 s。我曾在草稿里申请过 `timeout 14400` 的超限；最终 pa15 与全量运行都在 7200 s 内完成，该申请作废，没有超限。pa13 作废，未采用。

## B1 扫描（QCP 缺陷 B1）

命令（`dev/b1scan.sh`，日志 `logs/b1-scan.log`，rc=0）：

`python3 build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py run/rvv128/o/flat_goal.v run/rvv256/o/flat_goal.v run/rvv512/o/flat_goal.v run/avx2/o/flat_goal.v run/build/PreluBridge/flat_goal.v`

结果：5 个 goal 文件共 1099 个 VC（扫描器口径，包含各类 wit），检查了 16694 个 LHS 点到原子，**0 个 VC 在同一地址出现两次**（avx2 504 VC/4752 原子；bridge 25/206；rvv 各 190/3912）。局限（扫描器自述）：地址相等按去空白后的文本比较；数组/用户谓词不检查。设计上也避开了 B1：AVX2 一侧是工具 `--isa x86` 的指针形式输出，写堆的被调函数全用指针形参；RVV 与 bridge 同样。

## 已通过的内容

- **identity**：`impl/qs8-vprelu-avx2-u16.c` sha256 `cf831bed1f15aada1370f5cab92afd2612ab1d59fbe1bfb128ee1337e05d8df8`（与 XNNPACK `867d5a34` 逐字节相同）；`target/qs8-vprelu-rvv-u1v.c` sha256 `8e645dae1448ef235bbbe9b90518addf3403ea85f9a6a95c2f03809fae615cf1`。
- **lowering**：规则工具快照 `tool/rvv_ptr_lower/`（版本串 1.13.0，`rvv_ptr_lower.py` sha256 `6c61715975bced94361bf7c375935caf504f805d2682a8d4234abde521f68d13`，是仓库当前工作副本的逐字节拷贝）。`--isa rvv`：21 处改写、0 拒绝；`--isa x86`：归一化 + 指针形式 wrapper 共 190 处改写、0 拒绝（该输出与 1.10.0 的输出只差版本串，.c/.h 相同）。check.py 比较工具输出与已提交的 `proof/lowered/{rvv,x86}`（均相同），并检查带注释的 QCP 单元与工具输出逐 token 相同（只多 Require/Ensure/Inv/where/cut 注释）。没有手改源码，没有自写改写脚本，没有 manual-rewrites（QCP 无 do-while 崩溃）。
- **coq_core**：`proof/bridge/PreluCore.v` 的 `prelu_core_x86_rvv`：对任意 zp_a/zp_b/zp_out、任意 fp32 乘子（含 NaN/Inf/±0/denormal）、任意 min/max、任意 a/b，x86 语义（`min_ps/max_ps` 返回第二操作数规则）与 RVV 语义（`vfmin/vfmax` 非 NaN 优先、±0 规则）逐元素结果相同。`Print Assumptions` 仅白名单公理。
- **rvv_vc**：RVV 内核（do-while，`vsetvl` 采用 RVV 1.0 三段非确定模型，尾部任意，float 用比特 lane、向量用数组字段）在 VLEN 128/256/512 下 QCP 符号执行，137 VC/VLEN，全部证明，`Checked_flat` 模块。
- **avx2_vc**：AVX2 内核（16 字节循环、8 字节循环、1..7 的尾部；A、B 长度 `batch+16`，W 与输出长度 `batch`）在 QCP 中整核符号执行得到 380 个 VC。`gen_body_avx.py` 生成 32 个并行 Part 文件（每个 VC 一条顶层 Lemma + `Print Assumptions`），`Checked.v` 用 `Checked_flat : flat_goal.VC_Correct` 做模块 ascription；门禁要求 `Print Assumptions` 报告数等于 VC 数（380）且只出现白名单公理。其中 19 条手写引理（`proof/coq/PreluAvx/hand.v.in`：8 个 return_wit、`char_full1_undef`/`char_split_undef` 两个辅助 `Theorem`、wit_170/172/174/176 的尾部存储切分、wit_9 的直接析取选择等），其余 VC 由每类一条统一策略证明。`entail_wit_9`（尾部 batch=1..7 的 7 路析取）用显式 `orp_r1/orp_r2` 选取 + 叶子策略，单个 Part 约 55–63 min，是 Part 阶段的最长路径。
- **closure**：RVV 与 AVX2 两侧调用闭包检查通过：每个被调函数要么是合同库中的 intrinsic，要么是工具生成的 `qcp_p_copy_*` / `qcpo_*` 指针形式 wrapper（机械检查函数体恰为 `return INTRIN(形参按原序)` 的平凡转发，wrapper 头文件 sha256 记入 ledger），要么有被证明的函数体。宏 `XNN_UNLIKELY`（`(!!(c))`，`common.h`）不是函数调用，已在闭包标识符排除集合中注明。
- **bridge**：`spec.c`（仅 `equivalent`）+ `proof/bridge/bridge.c`（两侧合同）+ `proof/bridge/compare.c`（比较器 `compare_outputs`，函数体有证明）。15 个 VC，9 个手证（`proof/coq/PreluBridge/hand.v`：比较器边界、`batch+16 → batch` 切分与合并、`sublist 0 b L ++ sublist b (b+16) L = L`），其余统一策略。观察关系 `outputs_related x y := x = y`（int8 输出逐字节相同，`spec/observation.v`）由比较器后置条件落实。
- **witness（非空性）**：`proof/gen/witness_stmt.py` 从 QCP 为 `equivalent` 生成的第一个 VC 读出 Require（16 个纯条件、12 个空间原子、8 个 params 字段），`proof/witness/NonEmpty.v` 给出 batch=1、zp/min/max=0、乘子 +0.0f、字节全 0 的具体见证。**需监督者审核的前提**：QCP 把 `eval_addr_expr`、`sizeof_union_type` 留成抽象参数，没有"不同字段地址互异"公理，所以非空性依赖 params 联合体的 C 布局前提（字段 k 在 `params_pre + 4k`，`params_pre` 4 对齐且 `64 <= params_pre <= 2^32`），写在 `ledger.json`（`environment_premises["C layout"]`、`witness.layout_premise`），只用于见证，不进入任何等价性证明。
- **difftest（忠实性证据，不是证明）**：RVV 17 个具名 lane 函数（含 `vsetvl`、`vle8`/`vse8`），qemu-riscv64 7.2 与 11.1.3、VLEN 128/256/512，每个函数 576 例，0 失败；`vsetvl` 对每个硬件（VLEN, avl, vl）验证其满足 `vsetvl_rel`。x86 27 个具名 lane 函数，本机 AVX2 真指令，每个 500 例，0 失败。算术结果（vfmul/vfadd/vfmax/vfmin、mul_ps/add_ps）比较"数值相等或同为 NaN"；vfmv/vfmerge/vfcvt 与整数运算按比特。此外早先的整内核 QEMU 差分（AVX2 vs scalar vs RVV，4 种模式，batch 1..4099，VLEN 128/256/512，不同越界填充）全部逐字节相同，日志 `logs/dt-*`。
- 合同库（共享、按 ISA 一份，sha256 记在 `ledger.json`）：RVV `contracts/rvv/RvvLanes.v` + `rvv_contracts.h.in`；x86 `contracts/x86/X86Lanes.v` + `include/*.h`（由 `gen_x86.py` 生成，直接形式：返回值每个 lane 为 `store(&(__return.sK), int, 具名函数(操作数 lane))`，操作数按值消费）。合同均为函数式，无 `False`，无存在量词式后置条件。

## 目标生成记录（target_generation）

XNNPACK 867d5a34 没有 qs8-vprelu 的 RVV 内核，目标 `target/qs8-vprelu-rvv-u1v.c` 由 worker 手写并冻结：LMUL 数据 e8m1 → 中间 i32/f32 m4 → 窄化 i16m2 → i8m1；算法逐操作沿用 AVX2：int32 PReLU（`(a-zp_a)` 为负时乘 `(b-zp_b)`），fp32 乘 positive/negative multiplier，clamp 到 `[min-zp, max-zp]`，magic bias 12582912.0f 取整，减 `0x4B400000 - out_zp`，`vnclip` shift 0 饱和窄化。do-while 循环。一次编译通过差分。

## 修改清单（理由）

- **规则工具**：使用快照 `tool/rvv_ptr_lower/`（1.13.0；快照避免之后共享工具的变化改变本包）；输出在 `proof/lowered/{rvv,x86}`。`config-neon-xc.json` 的 sha256（`df022550…fab7`）随快照记在 ledger（本包不用 NEON）。
- **QCP 单元注释**：`proof/units/rvv/kernel.c.in`（RVV）与 `proof/gen/gen_avx_unit.py` 的输出（AVX2）只在工具输出上添加 Require/Ensure/Inv/where/cut 注释，check.py 校验去注释后逐 token 相同。AVX2 单元的循环不变式与 cut 事实（`TAIL_FACTS`、`CUT_FACTS`）是注释，不是源码修改；作用是控制整核符号执行的规模（约 89 min）。
- **手写证明**：`proof/coq/PreluAvx/hand.v.in`（19 条）、`proof/coq/PreluBridge/hand.v`（9 条）；辅助引理一律写成 `Theorem`（生成器把 `hand.v.in` 第一个 `^Lemma ` 之前的文本当作前言）。
- **bridge 策略集拆分（本轮新增）**：AVX2 单元使用 `proof/c/PreluAvx/avx_char.strategies`（规则 4,6,7,13,14,15,18,19,20,21,22）+ `proof/coq/PreluAvx/avx_char_strategy_proof.v`。bridge 单元改用独立策略集 `proof/c/PreluBridge/avx_char.strategies`（同上去掉规则 21）+ `proof/coq/PreluBridge/avx_char_strategy_proof.v`（去掉规则 21 的证明，goal 导入改为 `PreluBrStrat`），`header.v` 与 check.py 的 `stage_bridge` 改用 `PreluBrStrat` 命名空间。**依据**：完整策略集下 QCP 对 `compare_outputs` 符号执行失败；对规则二分（`dev/sv.py` + `dev/svrun.sh`，日志 `logs/sv_*.log`）：去 19 失败；去 18+19 失败；去 20+21+22 通过；去 18–22 通过；去 21 通过；去 22 失败；去 20 失败；去 21+22 通过。结论：规则 21（`store(?q,char,?v)` 拆分）单独导致失败。策略是 hint rule，不改规格；bridge 保留规则 4–20、22，证明完整，Qed 结束。
- **check.py 修复**：closure 的标识符排除集加入宏 `XNN_UNLIKELY`；`stage_avx2_vc` 在调用 `gen_avx_unit.py` 后 `makedirs` 输出目录；`stage_bridge`/`stage_witness` 的策略路径与命名空间如上。
- **新增 shim**：无。**manual-rewrites**：无。**新增条件**：C-010（见下）。
- `dev/`、`probe/`、`proposals/`、`run0/` 是开发辅助，不属于最终包（`run/` 是最后一次全量运行的输出）。

## 新增条件

**C-010（`spec.c` 中标记 `[VEKTO-C-候选]`，已按监督者 11-07 裁定缩小到证明实际使用的部分）**：
- 文本：`-2147483648 <= mn - zpo <= 2147483647`，`-2147483648 <= mx - zpo <= 2147483647`，`-2147483648 <= 1262485504 - zpo <= 2147483647`。**不对任何 zero point 加 int8 范围**。
- 依据：`xnn_init_qs8_vprelu_scalar_params`（microparams-init.c:937-960）的 zero point 来自 int8 量化参数，天然满足这些合取子；`output_min - zpo`、`output_max - zpo`、`0x4B400000 - zpo` 在共用标量 prelude 里对极端 int32 `zpo` 有有符号溢出 UB，这是唯一需要它们的地方。
- 证明恰好用到这三个合取子；`zpa`、`zpb`、`zpo` 的 int8 范围不用（两侧都用环绕向量减法，`prelu_core_x86_rvv` 对任意 int32 zero point 成立）。
- **原始不等价结论：无**。差分测试（mode 2：任意 int32 zero point + 任意 float 乘子含 NaN/Inf/denormal）显示 AVX2 与 RVV 一致；该条件只为排除 C 层 UB。
- 另：16 字节越界读（XNN_OOB_READS）按监督者裁定建模为 `Zlength(A) == batch+16`、`Zlength(B) == batch+16`，仅 AVX2 合同使用；RVV 合同只要求 `batch`。

## 环境前提（`ledger.json`）

- RVV：`frm = RNE`；`vxrm = RNU` 仅用于 shift 0 的 `vnclip`（舍入无影响）；`vsetvl` RVV 1.0 非确定三段模型；tail-agnostic；VLEN 128/256/512。
- x86：MXCSR = RNE，DAZ = 0，FTZ = 0；小端；AVX2，未用 F16C。
- NEON：未使用。HVX：未做。

## NaN 政策

最终观察是 int8 输出，字节相等（`outputs_related x y := x = y`）。算术 NaN 载荷不可见：clamp（fmin/fmax）在 magic-bias 加法之前去掉 NaN（`prelu_core_x86_rvv` 覆盖 NaN/Inf/±0/denormal 乘子）。lane 函数 difftest 对算术结果用"数值相等或同 NaN"，对 vfmv/vfmerge/vfcvt 用按比特。

## HVX

未做。算法含 fp32 乘法、clamp、magic-bias 取整，必须逐位复现 IEEE 单精度；HVX 需要 qf32/IEEE sf 指令，QEMU 7.2 与 11.1.3 都不能执行，建模只能是"未验证前提"。按规则报告而不是臆造，因此没有 HVX 目标。

## 局限与待监督者审核

1. 非空性见证的 C 布局前提（见 witness 一节）；如需改成别的形式，需提交用户。
2. 只证部分正确性（QCP VC 的可靠性），没有终止性定理。
3. 整包约 3.5 h，其中 `entail_wit_9` 所在 Part 约 55–63 min；若要缩短可再拆 Part（改 `gen_body_avx.py`），我没有做，因为不改变结果。
4. 红线核对：无 `Admitted/Axiom/Parameter`（门禁扫描 + `Print Assumptions` 白名单）；没有缩小输入域（C-010 只排除 C 层 UB，见上）；没有换成参考实现。

## 发现的问题

- **QCP 行为**（可复现，均已绕过或记录）：
  - 策略规则 21（`store(?q,char,?v)` 拆分）使 `compare_outputs` 的符号执行失败（二分证据见上）；用拆分策略集绕过。
  - 按值结构体的数组字段使 QCP 前端静默崩溃 → x86 走工具的指针形式；局部结构体里的 float 数组字段类型推断失败（QCP-001）→ float 用比特 lane。
  - 按值结构体形参需要在调用点带 `where`；嵌套向量值调用必须提升（工具已支持）。
  - flat 标量字段的 AVX2 单元符号执行随存活向量变量近似指数增长（`probe/blk/p10..p22.c`：K=10→3 s，14→17 s，18→55 s，22→149 s）；指针形式 + cut/事实标注后整核约 89 min。机制我没有查证，不下断言。
  - QCP 把 `eval_addr_expr`、`sizeof_union_type` 留成抽象参数，没有字段地址互异公理。
  - `Inv` 必须写在循环之前并绑定 `@pre`；`/*@ */` 内嵌套 `/* */` 是语法错误；QCP 的 `**` 左结合。
  - Coq `lia` 对 `(p+28) mod 4 = 0` 之类要用 `Z.add_mod`。
- **沙箱**：heredoc 中的 `!` 变成 `\!` 会破坏 `entailer!`，Coq 文件一律用 Write 工具写；后台作业必须用 `run_in_background`，且不要加 `&`。
- 没有发现 AVX2 与 RVV 的行为不等价（无反例）。
- **重试记录**：(1) 早先一次 rvv_vc 因禁词扫描误报失败，改词边界后通过；(2) 11-09 的 quota 中断后恢复；(3) 整核 QCP 迭代 pa2…pa15（pa13 作废，pa14 超时，pa15 成功）；(4) 完整 check 在 closure（`XNN_UNLIKELY`）、avx2_vc（目录）、bridge（规则 21）三处各失败一次，修后全量重跑（`logs/check-full2.log`、`check-full3.log` 是失败的前几次，`check-full4.log` 是最终通过的一次）；(5) 全量运行后跑过一次 `--only identity`（只覆盖 `run/result.json`）。
- 下一步：监督者复检（从空目录运行 `proof/check.py`）。

## 文件清单（交付件）

`impl/`、`target/`、`spec.c`、`spec/observation.v`、`proof/bridge/`、`proof/witness/`、`proof/lowered/`、`proof/units/`、`proof/c/{PreluAvx,PreluBridge,PreluRvv}/`、`proof/coq/`、`proof/gen/`、`proof/check.py`、`proof/assumptions-allowlist.txt`、`tool/rvv_ptr_lower/`（快照）、`contracts/{rvv,x86,common}`、`difftest/`、`ledger.json`、`REPORT.md`。
