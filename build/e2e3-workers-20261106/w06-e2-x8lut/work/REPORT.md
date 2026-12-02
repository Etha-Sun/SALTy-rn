# W06 报告：E2 x8-lut（AVX2 源 ⇔ RVV 目标 ⇔ HVX 目标），第 2 轮

## 结论
**最新（第 3 轮，11-09 门禁补齐）：见文末"第 3 轮"一节——`work/pkg-v3/`（搬动副本 `pkg-v3-moved`）从空目录跑 `proof/check.py` rc=0、`passed=true`、28 个门禁全真。** 以下是第 2 轮（v2 包）的结论：

**完成（待监督者预审 `ledger.json::review_pending` 中的两项，其中 HVX `vtail` 对齐前提为"待审"）。** 三个内核（AVX2 源 `xnn_x8_lut_ukernel__avx2_u128`、RVV 目标、HVX 目标）的整核 QCP 证明，加上 `equivalent()` 和非空性见证，都由同一个入口 `proof/check.py` 从空目录跑通。最终一次：见文末"最终命令"一节（`runs/f1`，`logs/check_f1.log`，rc 与 `passed` 在该节记录）。

没有出现反例；新增的条件只有 C1–C3（C-011/C-012，见下），以及 spec 里已有的 C-018（四个缓冲区互不相交）。

## 最终命令与证据
- 命令：`cd work && bash scratch/run_chk.sh f1 ALL`，实际执行 `.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir runs/f1`（`runs/f1` 事先不存在）；日志 `logs/check_f1.log`，状态 `runs/f1/status.json`。结果写在本文末"f1 结果"。
- 中间验证（只验 AVX2）：`runs/a1`（`--only avx2`，rc=0，gates 全真：`avx2_goal_matches_lowered`、`avx2_print_assumptions`、`avx2_call_closure`），`logs/check_a1.log`。记录的耗时：QCP 整核 2095 s；goal 编译 413 s；32 个分片各 975–1338 s（并行 32）；FinalCheck（744 条 Print Assumptions）1043 s。
- Print Assumptions 只出现白名单公理（`proof/assumptions-allowlist.txt`）：CNotation.* 类型/地址公理、`Classical_Prop.classic`、`functional_extensionality_dep`、`propositional_extensionality`、`SeparationLogic.Snaive_C_Rules64.eval_addr` 等 QCP/Coq 标准件；没有 `Admitted`/新 `Axiom`。
- B1 审计（QCP 缺陷 B1：按值结构体实参）：`python3 build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py --list proof/lowered`，日志 `logs/scan_goal_b1.log`。结果：12 个 goal 文件、1170 条 VC、检查了 1791 个 LHS 点对关系，**0 条 VC 出现同地址重复的 LHS**（AVX2 787 VC/950 原子，HVX 147/283，RVV 各 VLEN 51/172，equivalent 13/42，策略 goal 各自 0 原子）。限制：地址相等按文本判断，数组和自定义谓词不检查。
- 门禁（`check.py`）：identity（源 sha256、合同库 sha256、`proof_files`、`lowered_files` 的 sha256）；no_forbidden_text；规则工具重新生成与 `proof/lowered/` 逐字节一致（RVV 三个 VLEN、HVX、AVX2）；策略 goal 一致；QCP goal 与 `proof/lowered/*/…_goal.v` 一致；Print Assumptions 白名单；调用闭包；RVV VLEN 128/256/512；非空性见证。
- 进程：本轮的后台 coqc/qcp 均已结束（见"问题"里的残留进程事件）。

## 源与目标
- 源：`impl/x8-lut-avx2-u128.c`（逐字节拷贝，sha256 `49af599e…028e`，`benchmark/XNNPACK` @ `867d5a34`）。目标：`impl/x8-lut-rvv-u8v.c`（`d2ccff7d…154a`，vsetvl_e8m8 + vle8 + vluxei8 + vse8，VLEN 无关）；`impl/x8-lut-hvx-vlut32-u128.c`（`08ec0f61…eee7`，vror 64 + vshuff(-1) 重排半表，8 条 vlut32/vlut32or，尾部整向量读 + 128 字节栈缓冲）。目标生成与 3175 例差分测试沿用第 1 轮（0 不一致）。
- 规则工具：`tools/rvv_ptr_lower` v1.14.0（sha256 与 `config_sha256` 在 ledger）。AVX2 与 HVX 都用出参/指针形参形式；没有 NEON 一侧。没有手写改写，也没有 `manual-rewrites/`（QCP 没有在 do-while 附近崩溃）。

## 证明结构（三个整核）
- **RVV**：VLEN 128/256/512 各 55 条义务，全部 Qed（第 1 轮已通过，本轮 f1 重跑）。intrinsic 合同库 `contracts/rvv.h`，差分测试（QEMU 7.2）各 VLEN 216 例/组。
- **HVX**：`proof/lowered/hvx`：147 VC；证明 `proof/coq/hvx/kernel_proof.v`，数学核 `proof/bridge/hvx/{HvxLutCore,HvxLoop}.v`（`hvx_lut_core`：`TB` 256 字节、`X` 字节向量 ⇒ 目标顺序的 vror/vshuff/vlut32 序列 = 逐字节查表）。合同库 `contracts/hvx.h` + `HvxModel.v` + `HvxStructModel.v`（函数式合同：每个 intrinsic = 具名 Coq 函数作用于输入 lane）。
- **AVX2**：`proof/lowered/avx2/avx_kernel_exp_goal.v`（39 MB，787 VC；其中 744 条在 `VC_Correct` 里；由 32 个分片 `proof/coq/avx2/shard_00..31.v` 共 720 条引理 + `CheckedAvx2/CheckedMod1`（策略证明）覆盖）。`kernel_proof.v` 里 `Module Checked : avx_kernel_exp_goal.VC_Correct` 对每条 VC `exact sp_<名字>`。数学核 `proof/bridge/avx/{Avx2LutCore,LutAvx,AvxChain,AvxVec}.v`：16 级 pshufb 链 = 逐字节查表（`chunk16`/`chunk32`）、尾部 8/4/2/1 存储阶段。匹配器 `AvxMatch.v`（`mm_loop`、`mm_lsplit_at`），范围/算术 `AvxRange.v`，lane 闭合 `AvxLane.v`。
  - 691 条安全/partial_solve（含 `_pure`、`_aux` 拆分）VC 用统一的 M（匹配器）或 T（entailer）策略；27 条 entail 与 2 条 return 用 `all:` 流水（`pure_close`、`land_close`、`tail_fin`、`solve_chain`……）。分片生成脚本 `scratch/gen_shards.py`（按单个 VC 在 `scratch/pvh/` 的编译耗时装箱）。分片文本不含 `Admitted`/`Axiom`/`Parameter`（check.py 的 FORBIDDEN 检查）。
  - intrinsic 合同库 `contracts/avx.h`（由 `gen_avx.py` 生成）+ `AvxModel.v`/`AvxLists.v`/`AvxStructModel.v`：每个 intrinsic 的合同写成具名 lane 函数；差分测试 589024 例对真机 gcc `-mavx2` intrinsic，0 不一致（`contracts/difftest/avx/results.txt`）。
- **`equivalent()`**：`spec.c` 只含 `equivalent`（调用顺序 AVX2、HVX、RVV；Ensure 为 `outputs_related(LA,LB) && outputs_related(LA,LC)`，`outputs_related l r := l = r`，整数 kernel 逐字节相等，无 NaN 问题）；8 条义务全部 Qed。非空性见证：`proof/witness/NonEmpty.v`，命题由 QCP goal 机械提取（batch=1、N=128、table 地址 16 对齐等具体实例）。

## 本轮修改清单（含理由）
- `proof/bridge/avx/AvxMatch.v`：新增 `mm_lsplit`/`mm_lsplit_at`（LHS 数组按偏移拆分的匹配步，VC 374 需要）。
- `proof/bridge/avx/AvxLane.v`：`conv_eq` 先 `autorewrite with avxv` 再 `reflexivity`；新增 `Strategy opaque [av_xor av_pshufb av_sub8 av_subs8 av_ldw av_set1_8]`。**理由：** 之前整条 entail 引理 3/5/7 在 Qed（内核检查）上超过 3000 s（战术全部 60 s 内完成，内核比较两个 16 级链时展开 `av_xor` 等叶子函数导致爆炸；`with_strategy` 只对战术起作用，内核不看）。独立复现（`scratch/t32`）：同一等式 Qed >4 min；加上全局 `Strategy opaque` 后 conv 6.9 s + Qed 1.5 s。这只改内核的展开优先级，没有任何逻辑内容，不引入公理。entail 3/5/7 修复后分别 136 s/51 s/479 s。
- `scratch/gen_all.py`/`gen_shards.py`：M 策略加入 `UndefStructPred__m256i/__m128i` 的 unfold+`csimpl`（匹配器的 `mm_addr` 忽略它）；`_pure` 与 `Wit ... (A) \/ (B)` 类 VC 要先 `left`/`right` 再 `intros`；VC 374 用 `d_` 变体（LHS 拆分）。
- `proof/check.py`：`build_avx2`（分片并行 coqc，`prlimit --as=32 GiB`，`ulimit -s unlimited`）；`check_identity` 新增验证 ledger 的 `proof_files` 与 `lowered_files` 的 sha256。
- HVX 差分测试改指向新合同库：`contracts/difftest/run_hvx_difftest.sh` 现在把 `contracts/HvxModel.v`（HvxL）与 `proof/bridge/hvx/HvxLutCore.v`（HvxP）在 `scratch/hvxdt` 里重新编译后做比较，`hvx_common.h` 的 import 改为 `From HvxL/HvxP`。结果 `contracts/difftest/hvx_results.txt`：vror 340、vshuff+lo/hi 1032、vlut32 660、vlut32or 660、vloadu 385、vstore 385、vtable 组合 40、整块 `hvx_lut_block` 60，共 3562 例 0 不一致；负对照（故意写错的模型）全部出现不一致（vror 272/340，vlut32 518/660，vshuff 1032/1032）。QEMU 7.2 `-cpu v67`，`__HVX_ARCH__=66`，`__HVX_LENGTH__=128`。
- `ledger.json`：新增 `avx_struct_model` 合同库、`proof_files`、`lowered_files`、`hvx_difftest`、`review_pending`，更新状态与 HVX 环境前提。
- 没有新增 shim、没有新增 `[VEKTO-C-候选]`，没有改 `impl/`。

## 条件（`[VEKTO-C-候选]`，沿用第 1 轮，待监督者审核；依据在 `ledger.json::conditions`、`spec.c` 注释）
- **C1/C3**：输入范围 `N >= round-up(batch,128)`（HVX 整向量尾部读；包含 AVX2 的 `round-up(batch,16)`）。依据 `include/xnnpack.h` 的 `XNN_EXTRA_BYTES`（x86 16，Hexagon 128）。
- **C2**：`table % 16 == 0`（AVX2 `_mm_load_si128` 对齐载入）。依据 `unary-elementwise-nc.c` 用 `xnn_allocate_simd_memory`，`XNN_ALLOCATION_ALIGNMENT`（x86 64）；`test/lut-microkernel-tester.h` 用 `XNN_ALIGN(64)`。
- **C-018**：输入与三个输出两两不相交（分离合取）；原位调用（输出别名输入）不在本规格内。这是建模限制，不是 XNNPACK 的前提（XNNPACK 允许原位）。
- 原始（没有 C1–C3）的结论保留：AVX2/HVX 越界读、AVX2 未对齐载入（未定义行为），不是输出值不同。RVV 不需要范围条件（vle8/vluxei8 尾部精确）。

## 环境前提（`ledger.json::environment_premises`）
- RVV：`frm = RNE`（整数 kernel 未使用），vsetvl = RVV 1.0 非确定三段模型，尾部任意值。
- x86：x86-64，SSE4.1+AVX2；纯整数，MXCSR/DAZ/FTZ 不参与。
- HVX：`__HEXAGON_ARCH__=67`，`__HVX_ARCH__=66`，`__HVX_LENGTH__=128`。
- **前提（HVX-vtail-align，监督者 11-09 已接受）：** 源码把局部数组声明为 `aligned(128)`，对齐由 C 语义保证，QCP 把它作为前提是忠实的（不是被证的性质）。原文：HVX 目标声明 `uint8_t vtail[128] __attribute__((aligned(128)))` 并用对齐的向量存储；QCP 局部数组规则把该局部数组的 128 字节对齐当作前提，这是 C 声明的性质，未证明。请监督者确认是否接受；若不接受，需要在合同里补一条对齐证明或改用 unaligned 存储（会改变目标，需另议）。

## 发现的问题与 QCP 行为线索
1. **Qed 比战术慢几个数量级（核心问题）：** 战术层 `reflexivity` 在 `with_strategy opaque` 下很快，但内核检查不遵守局部策略，会展开两边的叶子函数；表现为 `coqc` 在所有战术结束后卡在 Qed。处理：全局 `Strategy opaque [...]`（见上）。以后凡用 `with_strategy ... reflexivity` 的地方都应同时设全局策略。
2. `entailer!` 对大析取很慢；按 VC 种类用匹配器（`mm_loop`，只匹配最右 RHS 原子、需要语法地址键）+ `dump_spatial_left` 更稳。
3. 匹配器不识别 `UndefStructPred__m256i/__m128i`（LHS 里留成原子）：先 unfold 再 `csimpl`。
4. 缺少 LHS 数组拆分引理：补 `mm_lsplit`。
5. `Assert` 必须列出所有存活局部变量；`Wit ... (A) \/ (B)` 的右支（`_split_goal`）没有 `Forall byte`；`land_close`/`bnum` 在某些目标上会挂住（加 `timeout`）。
6. `_pure` VC 是对齐目标（如 `(table_pre + 48*sizeof(UCHAR)) % 16 = 0`，由条件 C2 提供 `table_pre % 16 = 0`）。
7. QCP 局部数组规则 25–28；栈溢出和 OOM 要区分（coqc 必须 `ulimit -s unlimited`，`run_ent.sh` 缺这一项曾使 wit 6 栈溢出）。
8. 被调合同里带存在量词的数组范围会被匹配成调用点可见的任一数组，调用顺序影响证明（RVV 放最后）。`/*@ include strategies */` 必须写在被验证单元里；goal 里 `÷` 是 `Z.quot`、`%` 是 `Z.rem`。
9. 某次 QCP 日志（wkH1）出现 "cannot read back staged output … .sacgen.tmp" 的 fatal 但 goal 文件已生成；最终 `a1`/`f1` 里 QCP rc=0，没有该问题。
10. **后台进程可见性：** 每次工具调用有独立 PID 命名空间，`pgrep` 看不到上一次调用启动的后台 coqc。后果：旧的 `run_ent2.sh`（7200 s 超时）在新库修好之后才结束，覆盖了 `ent_entail_wit_{3,5,7}.log`（rc=124，旧库）；已用新库重跑恢复（rc=0）。教训：后台任务的日志文件名要带版本号，不要复用。没有残留的 coqc/qcp。

## 重试记录
- RVV：`run_rvv1` Inv 锚点写错（do-while 是 `} while`）；`.vo` 路径不一致；第 3 次起通过。
- `equivalent`：qcp rc=127（没经 env-exec）；缺 `include strategies`；HVX N 范围匹配失败（调整调用顺序）。
- AVX2：整核 QCP 多次（wkfull5 2628 s、wkB1 1812 s、wkD1 827 s、wkE1 1860 s/8.7 GB、wkF1 2536 s/8.9 GB、wkG1 2380 s/8.9 GB、wkH1 2469 s/8.9 GB）；`a1` 2095 s。逐 VC 证明变体：`a`/`b`/`c`（M/T × left/right/无）；`_pure` 因 `intros` 在 `left/right` 之前失败 → 调整顺序；UndefStruct 类 191 个 FAIL → 加 unfold+csimpl 后 190 个通过，余下 374 用 `d_` 变体。
- 工具/环境类：heredoc 把 `!` 写成 `\!`（多次，用 `sed` 修）；`run_in_background` 里再加 `&` 会杀掉任务；3000 s 超时（Qed 慢，见问题 1）；重复启动导致日志覆盖（问题 10）。
- HVX：整核 QCP 约 52 s，check 约 8 min。

## 下一步 / 需要监督者
- 预审 `ledger.json::review_pending`：HVX `vtail` 对齐前提（待审）；AvxLane 的 `Strategy opaque`（仅内核转换提示）。
- 审核条件 C1–C3、C-018。
- 建议：`Strategy opaque` 写进共享的 intrinsic/lane 库模板，并写进 PROOF-GUIDE（Qed 慢的诊断方法：`Time` 每个战术 + 独立复现）。

## f1 结果
- 命令：`bash scratch/run_chk.sh f1 ALL`（`env-exec.sh python3 proof/check.py --jobs 32 --run-dir runs/f1`，`runs/f1` 事先不存在）。
- 结果：**rc=0**，`runs/f1/status.json` 中 `passed=true`，`missing_gates` 为空；全部门禁为真：identity、no_forbidden_text、lowering_regenerated（RVV/HVX/AVX2）、strategy_goals_match_lowered（含 avx、hvx）、equivalent_goal_matches_lowered、equivalent_print_assumptions、nonemptiness_witness、rvv_call_closure、rvv_vlen_128_256_512、print_assumptions、hvx_goal_matches_lowered、hvx_print_assumptions、hvx_call_closure、avx2_goal_matches_lowered、avx2_print_assumptions、avx2_call_closure。
- 日志：`logs/check_f1.log`；运行目录 `runs/f1/`。开始 07:44，结束 09:32（2026-11-09，PST）；其中 AVX2 段：QCP 整核约 35 分钟，goal 编译约 7 分钟，32 个分片并行约 20 分钟，kernel_proof 与 FinalCheck 各约 15–20 分钟。
- 运行结束后无残留 coqc/qcp 进程。
- 仍待监督者预审的事项见 `ledger.json` 的 `review_pending`（HVX `vtail` aligned(128) 前提；`Strategy opaque` 仅为内核转换提示，无逻辑内容）。

---

# 第 3 轮（11-09 监督者门禁补齐）：`work/pkg-v3/`

## 结论（第 3 轮）
**完成。** 在新目录 `work/pkg-v3/` 里补齐了"门禁的最低要求"六条，证明本身未改；把包复制到 `work/pkg-v3-moved/`，从空目录 `runs3/m1` 跑完整 `proof/check.py`：**rc=0，`passed=true`，`missing_gates=[]`，28 个门禁全真**（含 6 个新门禁），用时约 60 分钟（10:13–11:12 PST），没有超过 2 小时上限。旧包（`work/` 下的 v2）保留不动。

## 最终命令
```
cd work
.local/qcp/env-exec.sh python3 pkg-v3-moved/proof/check.py --jobs 32 --run-dir runs3/m1      # rc=0
```
日志 `logs3/check_m1.log`，状态 `runs3/m1/status.json`（`command_line` 字段记录了完整命令行）。`pkg-v3-moved` 与 `pkg-v3` 经 `diff -rq` 逐文件相同（"包可搬动"的证明：跑的是搬动后的副本，路径与 pkg-v3 不同）。

## 六条要求逐条
1. **合同逐字相等**（`contract_gates`）：从 QCP 实际读到的预处理单元（三个内核单元 `rvv128/256/512`、`avx2`、`hvx` 的 `*_exp.c`，和 `spec.c` 的 `unit_exp.c`）里，用括号匹配的正则取出每个内核的 **函数名 + 形参签名 + `/*@ … */` 合同全文**，只做空白归一化，与 `proof/bridge/bridge.c` 逐字比较（唯一的非空白归一化：签名里去掉 `restrict` 记号——avx.h/hvx.h 用 `#define restrict` 把它抹掉，bridge 里还在）；同时要求 bridge 里的合同等于 `ledger.json::contract_fingerprints`（sha256，钉死的审阅值）。`status.json::contract_identity` 记录比较了 8 个（单元,内核）对。因为单元本来就是从 bridge 注入的，只比较两者不能证明什么，所以又做了**变异检查**（`contract_identity_mutation`）：对三个内核各把 bridge 合同里的 `0 < batch` 改成 `1 < batch`（一个字符），走真实的注入代码（`assemble_*` 带 `bridge_text` 参数）与真实的 `gcc -E`（spec.c 放进变异目录）重新生成单元，分四种情形：全部由变异 bridge 生成（被钉死的指纹拒绝）、只改 bridge、只改内核单元、只改 spec 单元，共 12 例，**全部被门禁拒绝**，原因记在 status 里。与之相配的还有已有的"QCP goal 与 `proof/lowered/*_goal.v` 逐字节一致"：合同变一个字符，goal 也会漂移。
2. **difftest 在门禁里重跑**（`run_instruction_difftests`、`run_kernel_difftests`）：每次运行都重新生成 Coq 数据文件并编译：AVX 用本机 gcc 真实 intrinsic（25 个 Coq 函数组、589024 例）；RVV 用 QEMU 7.2，VLEN 128/256/512，各 216 例 × 4 组（vsetvl_rel、vluxei8 对 lut_list、vle8、vse8）；HVX 用 qemu-hexagon v67（8 组 + 3 个负对照，负对照出 272/518/1032 个不一致，证明 harness 能抓错）。`contracts/difftest/run_hvx.sh` 是新写的、参数化的 HVX 驱动（原 `run_hvx_difftest.sh` 写死了 scratch 路径，已删除；v2 存下来的 `results.txt` 也删了，证据只来自门禁当次运行）。**覆盖检查**（`check_difftest_coverage` + `contracts/difftest/coverage.json`）：三个合同库里每个合同（AVX 25 个、RVV 4 个、HVX 9 个）都登记；从合同 Ensure 里机械提取出用到的 Coq 函数，必须在 `function_groups` 里有映射，映射到的 difftest 组必须出现在这次的结果里且 cases>0、mismatches=0；没有指令语义的合同（`qcp_copy___m256i/m128i`、`qcp_p_copy_HVX_Vector`，结构体值复制）要写明理由。另外 **XNNPACK 内核本身**（`impl/` 原版逐字节，`difftest/lut_dt.c`）在标量参考、AVX2 本机、RVV（QEMU VLEN 128/256/512）、HVX（v67）上各跑 3175 例，全部 BAD 0，**六份输出逐字节相同**（sha256 f169a50d…113a1），记在 `status.json::difftest_kernels`。
3. **原版反例：** `status.json::inequivalence = "not applicable: no inequivalence"`，并写了理由：C1–C3 是 XNNPACK API 前提（`XNN_EXTRA_BYTES` 过读许可、表 16 字节对齐），排除的是未定义行为，不是值的差异；本对在 `equivalent` 的域上被证明逐字节相等，没有 A≢B。
4. **命令行与开关：** `check.py` 里的 `--update-lowered` 以及所有 `if r.update` 分支已**删除**（包不会被门禁写入）；`status.json` 记录完整命令行（`command_line`）和 `update_switch`；`--only` 保留作开发用，但 `--only` 运行的 `passed` 恒为 false，**退出码 3**（不是 0）；任何门禁缺失也是 rc≠0。
5. **规则工具钉死：** 沿用 `ledger.json::rule_tool` 的 sha256（保持），新增 `check_tool_pin`：每次运行在三个降级之前检查 `rvv_ptr_lower.py` 和 `config.json` 的 sha256（以前只有 AVX2 降级检查）。工具用的是仓库里的版本（v1.14.0），没有私有补丁。
6. **辅助函数：** 新门禁 `no_c_bodied_helpers`：机械解析三个原版 `impl/*.c`（去注释、去预处理行、按花括号深度），要求顶层函数定义恰好只有内核本身，所以没有"带 C 函数体的辅助函数被当成合同"的情形；调用闭包门禁仍要求所有被调函数都在合同库里。

## 为不超过 2 小时做的提速（不改变任何被证内容）
- AVX2 的 QCP（最长的串行一步）与 Coq 步骤解耦，在运行开头就起一个线程（`avx2_qcp`），之后 `build_avx2` 再等它；
- AVX2 的 744 条 Print Assumptions 拆成 32 个 `FinalCheck_NN.v` 并行（原来一个文件 1500 s，现在每块约 40–60 s）；输出按 `pa_<i>.out` 汇总，白名单检查不变。
- 差分测试在运行开头并行启动，不在关键路径上。

## 本轮 B1 扫描
`cd pkg-v3 && python3 build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py --list proof/lowered`（绝对路径同上），日志 `logs3/scan_goal_b1_v3.log`：12 个 goal 文件、1170 条 VC、1791 个 LHS 原子，0 条重复地址 LHS（`proof/lowered` 与第 2 轮逐字节相同）。

## 局限与说明
- 契约指纹（`contract_fingerprints`）是我在更新 ledger 时从当前 bridge 算出的，不是外部独立审阅的值；它的作用是让"改 bridge"必须同时改 ledger，由监督者在 diff 里看到。真正独立的锚点是 `proof/lowered/*_goal.v`（检入的 QCP goal，含合同的 Require/Ensure）。
- AVX 与 RVV 差分没有做负对照（HVX 有）；它们对比的是真机/QEMU 的实指令输出。
- 差分用 QEMU 7.2（hexagon v67、riscv64 v1.0）；AVX 用本机 CPU 与 gcc 11.4。这些是忠实性证据，不是证明。
- 其余（HVX `vtail` aligned(128)、`Strategy opaque`）监督者已接受，按监督者意见应在"前提"里写明 vtail 对齐：见上文"源与目标"/`ledger.json::review_pending`。
- 本轮没有失败重试：`--only difftest` 部分运行一次通过（`runs3/d1`），分块 FinalCheck 的小测一次通过（`scratch3/t_final.py`，两块），完整运行一次通过。
- 运行结束后无残留 coqc/qcp 进程（本会话可见范围内）。
