# W04 报告：E3-33 s8-rmax（NEON u32-acc2 ↔ RVV u8v）正控

## 结论

**完成（修正变体 V-006）+ 原版反例（XNN-003）。**

- 修正变体 V-006（B 里 `__riscv_vmax(vmax, vinput, vl)` → `__riscv_vmax_vv_i8m8_tu(vmax, vmax, vinput, vl)`）与原版 NEON A 整数精确等价，已在 VLEN = 128 / 256 / 512 三个值下证明；`proof/check.py` 从空目录运行，**rc = 0**，10 个门禁全部通过。
- 原版 B（`s8-rmax-rvv-u8v.c`）与 A **不等价**（XNN-003：尾部不可知的 `vmax` 使累加器尾部 lane 可被置为全 1，反例见下）。"A ≢ B" 的原始结论保留。V-006 是 L1 候选，**需监督者审核**；没有加任何输入条件（`ledger.json: conditions = []`）。
- 没有新增 `Axiom` / `Admitted` / `Parameter`。`Print Assumptions` 只出现白名单内的 15 个公理（见下），其中 `CNotation.rvalue_expr_equiv` 是监督者已批准的增项。

## 最终命令、退出码、日志

```
cd /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w04-e3-s8rmax/work
dev/runcheck.sh r3     # = env-exec.sh python3 proof/check.py --jobs 32 --run-dir scratch/runs/r3（目录先清空）
```

- 退出码：**0**。运行目录：`scratch/runs/r3/`（空目录开始，96 个本地 Coq 模块全部新编译，`--jobs 32`，无 OOM）。
- 控制台日志：`logs/check_r3.log`（末行 `rc=0`）。关键产物已复制到 `logs/run_final3/`：`status.json`（门禁、调用闭包、公理使用计数、每条命令耗时）、`FinalCheck.v`、`difftest/summary.json`、`lowering/`（规则工具改写记录）、各单元 `*.log`。
- 门禁（`status.json: gates`）：`identity`、`lowering`、`units`、`qcp_goals_match_lowered`、`compile`、`final_check_modules`、`print_assumptions`、`nonemptiness_witness`、`intrinsic_difftest`、`call_closure` 全部 true。
- 耗时：`RmaxNeon-kernel_checked` 1403 s（98 个证明义务在一个模块里串行编译），`vmaxq_s8` / `vpmax_s8` 的 shim 函数体各约 600 s，`FinalCheck` 306 s；机器负载约 170–300。
- 调用闭包（`status.json: call_closure`）：`equivalent → {compare_outputs, xnn_s8_rmax_ukernel__neon_u32_acc2, xnn_s8_rmax_ukernel__rvv_u8v}`。RVV kernel 在 `RmaxRvv128/256/512` 三个单元里都有证明；NEON kernel 在 `RmaxNeon/kernel` 里有证明，`xnn_set1_s8`、`xnn_loadu_s8`、`xnn_max_s8`、`xnn_reduce_max_s8` 同在该单元里证明；所有 intrinsic（NEON 的 `vld1q_s8`、`vmaxq_s8`、`vpmax_s8`、`vdupq_n_s8`、`vget_lane_s8`、`qcp_vget_low/high_s8`，RVV 的 `qcp_p_*`、`__riscv_vsetvl_e8m8`）都有已证明的函数体（按 11-07 决定，这些体可以保留但不再是门禁要求）。
- 非空性见证（`Witness.v`，`status.json: witness_statement`）：存在 `0 < n ≤ INT64_MAX`、非空指针、`Init ∈ [-128,127]`、输入数组和满足 `equivalent` 前置条件的堆；见证用到的公理是 QCP 的 4 个 `sizeof_*` 参数。
- `spec.c` sha256 `eda3c407…`（只含 `equivalent`；Require：`0 < n <= 2^63-1`、输入可读、两个互异可写 int8 单元初值同为 `Init`、任意 int8；Ensure：返回 1 且 `outputs_related(X, Y)`，`outputs_related x y := x = y`，整数精确，无浮点/NaN 问题）。

## Print Assumptions（1012 个证明义务）

公理使用计数（`status.json: assumptions.axioms_used`），全部在 `proof/assumptions-allowlist.txt`：

- Coq 标准库：`Classical_Prop.classic`、`ClassicalDedekindReals.sig_not_dec` / `sig_forall_dec`、`FunctionalExtensionality.functional_extensionality_dep`、`PropExtensionality.propositional_extensionality`；
- QCP 2.1.4 的 C 语义参数/公理：`CNotation.sizeof_{struct,union,enum,alias}_type`、`eval_addr_expr`、`eval_addr_expr_congr`、`LE_arrow_field_congr`、`RE_addr_of_congr`、`rvalue_expr_equiv`、`SeparationLogic.Snaive_C_Rules64.eval_addr`。
- **新增的（非 QCP `Parameter` 的）`Axiom`：无。** 白名单本轮没有改动。

## Intrinsic 门禁（用户 11-07 决定）

- 每个 ISA 一个共享合同库，路径与 sha256 记在 `ledger.json: intrinsic_contract_libraries`：
  - NEON：`shim/neon/decls.h`、`shim/neon/model.h`、`proof/coq/RmaxNeon/Model.v`（`lane8`/`pack8`）、`proof/bridge/RmaxSpec.v`（`zmax`、`rmax_fold`）；
  - RVV：`shim/rvv/templates/fn_*.in`、`frontend.h.in`（按 VLEN 实例化 `@N@`/`@N8@`）、`proof/coq/RmaxRvv/Lanes.v`（`vmax_tu_list`、`vsetvl_rel`、`mx_inv`）。
  `check.py` 的 identity 门禁检查这些文件和差分测试文件的 sha256。
- 合同是函数式的：输出 lane = 具名 Coq 函数作用于输入 lane（`vmaxq_s8`：`zmax(a_i, b_i)`；`vpmax_s8`：`pack8(zmax(lane8(a,2k), lane8(a,2k+1)) …)`；`qcp_p_vmax_vv_i8m8_tu`：`vmax_tu_list(vl, M, Y)` 等），资源前后对应；没有 `False`；唯一的存在量词是 RVV 的尾部 lane（见"需审核项"）。
- 差分测试（门禁 `intrinsic_difftest`，`proof/lib/difftest.py`；硬件侧 `proof/difftest/neon_dt.c`、`rvv_dt.c`，xorshift 固定种子，含 -128/-127/-1/0/127 等边界值）：每个具名 Coq 函数用 `Compute` 求值，与 QEMU 真实指令结果逐 lane 比较，不一致即失败；`vsetvl_rel` 是关系，对每个硬件返回值用 Coq 证明 `vsetvl_rel N avl vl`。结果（`logs/run_final3/difftest/summary.json`，**全部 0 不一致**，共 16752 例）：
  - NEON（qemu-aarch64）：`vmaxq_s8` 4000、`vdupq_n_s8` 300、`vld1q_s8` 600、`vget_low_s8` 2000、`vget_high_s8` 2000、`vpmax_s8` 3000、`vget_lane_s8(.,0)` 1000；
  - RVV（qemu-riscv64 `-cpu rv64,v=true,vlen=V,vext_spec=v1.0`，V = 128/256/512 各一次）：`vmax_vv_i8m8_tu`（vd == vs2）200、`vle8_v_i8m8` 200、`vle8_v_i8m1(vl=1)` 200、`vmv_x_s_i8m1_i8` 200、`vredmax_vs` 300、`vsetvl_e8m8` 184。
- 这只是忠实性证据，不是证明；覆盖的是 kernel 实际用到的指令形态（vl=1 的 `vle8_v_i8m1`、vd == vs2 的 `vmax_tu` 等），不是整个 ISA。
- 已证明的 shim 函数体保留。如果监督者想缩短运行时间，可以去掉 `vmaxq_s8` / `vpmax_s8` / `vld1q_s8` 的函数体单元（约 20 分钟），只要求合同库 + 差分测试；这需要改 `check.py` 调用闭包门禁的 intrinsic 例外，我没有擅自改。

## 反例（原版 B ≠ A，XNN-003）

- 反例：VLEN = 128（e8m8，VLMAX = 128），`batch = 129`，输入全部为 -128，`Init = -128`。A 得 -128；B 在 QEMU `rvv_ta_all_1s=true` 下得 -1。
- 原因：累加器 `vmax` 先用 `vlmax`（首块 vl）个 lane 装入，后续较短的块（`batch = VLMAX + r`，`0 < r < VLMAX`）用尾部不可知的 `vmax` 合并，RVV 1.0 允许 lane `[r, vlmax)` 被置成全 1（-1），最后的 `vredmax` 又归约 `vlmax` 个 lane，所以 -1 混入结果。
- 复现与日志（`cex/run_rvv.sh`，zig cc rv64gcv + qemu-riscv64-static）：
  - `logs/cex-original-rvv-ta-all1s.log`：原版，`rvv_ta_all_1s=true`，三个 VLEN 共 9 处 MISMATCH（batch = VLMAX+1 与 2·VLMAX+3）；
  - `logs/cex-original-rvv.log`：原版，QEMU 默认（尾部保持不变），0 处 MISMATCH——该 bug 只在合法实现（尾部全 1）上出现，不是 QEMU 默认行为；
  - `logs/cex-fixed-rvv-ta-all1s.log`：V-006，同样条件下 0 处 MISMATCH（18 个 OK）。
- L1 流程：XNNPACK 对该输入没有限制（`batch` 为任意正字节数，`params` 未使用）；对照参考语义（int8 最大值，初值取 `output[0]`）A 正确，B 在 RVV 1.0 合法实现下错误。这是 B 的真 bug，不是输入域问题，**没有**加输入条件。
- 需要监督者确认是否按 XNNPACK 缺陷上报；可能同族的 `s8-rmin-rvv-u8v`、`u8-rmax/rmin-rvv`、`f32-rmax/rmin-rvv` 本任务未查。

## 包结构（v2）

- `impl/`：`s8-rmax-neon-u32-acc2.c`（sha256 `97cda781…1183d174`）、`s8-neon.h`（`92470941…`）、`s8-rmax-rvv-u8v.c`（`daf653e2…4963d841`），逐字节原版。
- `variants/`：`b_fixed.patch`（V-006 的一行补丁）与 `s8-rmax-rvv-u8v.fixed.c`；`check.py` 验证 `impl + patch = variant`。
- `spec.c`、`spec/observation.v`、`proof/bridge/`（`bridge.c`：两侧合同 + `compare_outputs`；`RmaxSpec.v`；`RmaxBridge/bridge_checked.v`）。
- `proof/lowered/`：规则工具输出（`rvv-orig`、`rvv-fixed`、`neon`）以及 QCP 生成的 goal 文件（bridge、RVV 两个 strategy、`RmaxRvv{128,256,512}` 各 9 个单元、NEON 12 个 shim 单元 + kernel + strategy）。`check.py` 每次重新生成并逐字节比对。
- `proof/check.py`：唯一入口；`proof/lib/{gates,parallel,gen_units,difftest}.py`。`ledger.json`（`dev/mkledger.py` + `dev/ledger_static.json` 生成）。
- 旁路（不属于证据）：`dev/`、`scratch/`、`cex/`。

## 规则工具输出（`tools/rvv_ptr_lower` v1.6.0，sha256 `7b9f073c7b75a1a3fd6c533c762daf72430b419f8bcc0f32c7e039611a022d8e`，vendored 副本逐字节相同，记在 ledger）

| 输入 | 改写 | 拒绝 |
|---|---|---|
| `impl/s8-rmax-rvv-u8v.c`（rvv-orig，只用于说明，未做证明） | 5 条（R1×3、R4、R6/R8） | 无 |
| `variants/…fixed.c`（rvv-fixed，证明所用） | 同上，5 条 | 无 |
| `impl/s8-rmax-neon-u32-acc2.c`（`--isa neon`） | **R23**（`*input++` → `*input; input += 1;`）、R15（do-while 条件里的 `--batch`），共 4 条记录 | 无 |

- NEON A 已用 v1.6 重新改写（上一轮的 v1.4 输出被替换），没有手改源码，也没有自写的改写脚本。改写记录：`proof/lowered/neon/s8-rmax-neon-u32-acc2.normalization.json`。

## 修改清单

- 规则工具输出：见上表。
- 新增条件：**无**。
- 程序变体：V-006（一行补丁），**需审核**。
- NEON 单元（本轮，C 函数体 + QCP 证明，无公理）：`proof/units/neon/kernel.c`（规则工具输出 + 单元包装）、`proof/units/neon/intrinsics.c` 及其拆出的 12 个 shim 单元（`qcp_assert`、`qcp_max_s8`、`qcp_read_s8`、`qcp_lane8`、`qcp_pack8`、`vdupq_n_s8`、`vld1q_s8`、`vmaxq_s8`、`qcp_vget_low_s8`、`qcp_vget_high_s8`、`vpmax_s8`、`vget_lane_s8`）。`int8x16_t` 是 16 个 `int8_t` 字段 `s0..s15` 的 struct，`int8x8_t` 是 `uint64`（`lane8`/`pack8` 为 Z 上的 Horner 表示）；`shim/neon/decls.h` 与各单元合同的一致性由 `gates.check_neon_contracts` 检查。
- NEON kernel 的 98 个证明义务：84 个由通用策略（`dev/neon/pk.py: generic`）生成，14 个手写（`proof/coq/RmaxNeon/kernel.hand.v`，含 `entail_wit_*`、`partial_solve_wit_23(_pure)`、`xnn_reduce_max_s8_return_wit_1`）。`proof/coq/RmaxNeon/kernel.body.v` 是合并结果，`check.py` 对其做禁用词检查（`Admitted`/`Axiom`/`Parameter` 等）。
- 白名单：本轮无新增。
- `check.py` 改动：增加 `intrinsic_difftest` 门禁和合同库 sha256 检查；Coq 单模块编译超时 900 s → 14400 s（`proof/lib/parallel.py`，NEON kernel 模块需要 ~23 分钟），`FinalCheck` 超时 900 s → 3600 s。这些只是超时，不改变任何判定。
- 环境前提（`ledger.json`）：RVV `frm = RNE`（本 kernel 纯整数，不涉及）；vsetvl 三段非确定模型；VLEN 128/256/512，e8m8；NEON AArch64、`FPCR.RMode = RN`、`FZ = 0`（不涉及）、小端；x86 / HVX 不使用。

## 需监督者审核的项

1. **RVV 尾部不可知的存在量词**：`qcp_p_vle8_v_i8m8`、`qcp_p_vle8_v_i8m1`、`qcp_p_vredmax` 的后置条件含 `exists T, Zlength(T) == … && … cons(x, T)`。这是 RVV 1.0 tail-agnostic 的忠实刻画（已定义 lane 是函数式的，尾部是任意值），但按"不写存在量词式的松散后置条件"的字面要求属于例外；`vsetvl` 也是关系 `vsetvl_rel`（RVV 1.0 三段模型）而不是函数。请确认可以接受。差分测试对尾部 lane 无从比较，只检查已定义 lane。
2. `qcp_p_vmax_vv_i8m8_tu` 合同要求 `qcp_a0 == qcp_a1`（vd 与 vs2 同一对象；上一轮已决定保留）。
3. V-006 作为 L1 候选。
4. 只证了部分正确性（QCP 的 VC 可靠性），没有终止性定理。

## 发现的问题与下一步

QCP / 工具线索：
1. **`sbst` 导致指数膨胀**：NEON `reduce_max` 的 4 级 `vpmax(pack8(zmax(lane8 …)))` 链里，`sbst` 把所有 `retval = …` 代入后项数按 8^k 增长，`partial_solve_wit_7_pure` 单独编译从 40 s 变成 >20 分钟不终止。对含 `zmax((lane8` 链的义务不做 `sbst`（`dev/neon/pk.py: generic`）即恢复到 17 s。
2. `unsigned long` 在 QCP 中为 32 位，`size_t`（typedef 为 64 位）才是 64 位；无符号参数的 VC 缺少取值范围事实。
3. `*p++` 的表达式级自增 QCP 不支持（已由 R23 解决）。
4. 按值传递/返回 struct 不被支持；局部 struct 变量需要用户提供 `UndefStructPred<T>`。
5. QCP 生成的义务是 `(full-heap) \/ (frame-reduced)` 的析取，`entail_wit_1/7` 需要 `left`（用到堆事实），kernel 返回义务用 `right`，通用策略要按名字分别处理。
6. QEMU 在 VLEN = 128 下曾有一次瞬时 segfault（后续复跑正常，未能稳定重现）。

XNNPACK 线索：原版 `s8-rmax-rvv-u8v` 的尾部不可知合并 bug（XNN-003，见反例）。

下一步（需监督者决定）：审核上面 4 项；决定是否按 intrinsic 例外去掉 `vmaxq_s8` / `vpmax_s8` / `vld1q_s8` 的函数体单元以缩短运行时间；决定 XNN-003 是否上报，并检查同族 kernel。

## 重试与失败记录

- `run r1`（`logs/check_r1.log`）：`RmaxNeon-kernel_checked` 被 `parallel.py` 的 900 s 单模块超时杀掉（机器负载 ~300）；超时提到 14400 s。
- `run r2`（`logs/check_r2.log`，被我中止）：卡在 `partial_solve_wit_7_pure` 约 2 小时；单独复现为 `sbst` 指数膨胀（`logs/kernel_try21.log`：TIMEOUT 301 s）。改 `dev/neon/pk.py` 后该义务 17 s（`kernel_try23.log`），98 个义务单独编译全部通过（`kernel_try24.log`：98 OK，0 FAIL），重新生成 `kernel.body.v`。
- `run r3`（最终，`logs/check_r3.log`，rc = 0）：从空目录，一次通过。
- 更早（上一轮）：`--update-lowered` 因文件集断言顺序 bug 失败；`rvalue_expr_equiv` 不在白名单（已获批准）；witness 里 `unfold INT64_MAX`（Notation）无效，改 `try lia`；`function_defs` 正则跨 `*/` 吞函数，已修。NEON kernel 逐义务调试见 `logs/kernel_try1..20.log`（`kernel_try17.log` 86 OK，其余在 try18–20 修复）。
- 两个 RVV 子 agent 和一个 NEON 子 agent（上一轮）没有收敛，其结果未使用，证明由我完成。strategy rule 14 不收敛，改用 `mod1` strategy。

## 事故记录（如实报告）

- 早期有一次在错误的工作目录里运行脚本，覆盖了 `build/qcp-kernel-framework/verification/qcp/verified/qs8-rsum/spec.c`（`work/` 以外的文件，违反"只写 work/"）。已从先前快照（sha256 `1c37e853…`）恢复，并删除误生成的 `impl/s8-neon.h` 残留；内容已恢复，但 mtime 与原先不同。建议监督者核对该文件的 sha 与 `git` 状态。此后所有命令都在 `work/` 下运行。
