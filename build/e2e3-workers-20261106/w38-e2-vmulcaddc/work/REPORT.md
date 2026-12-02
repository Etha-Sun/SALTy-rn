# W38 报告：E2-09 f32-vmulcaddc-minmax，x86 SSE → 仅 RVV（第二阶段进行中）

## 结论（最新，11-15）

**完成（待监督者复检）：** 从空目录运行 `python3 pkg/proof/check.py --jobs 32 --run-dir work/runs/r4`，**rc=0，所有 13 个门禁为 true，用时 5148 s**（`runs/r4/status.json`、`logs/check-r4.log`，各命令日志 `runs/r4/logs/`；status.json 记录了完整命令行，没有任何 `--update*` 开关）。包在 `work/pkg/`（v2 结构，`ledger.json` sha256 `63b74032…dc667`，49 个文件逐个钉住）。
- 库 `intrinsics-v1.7.0`（`contracts/unified/`，SHA256SUMS sha256 以 `bcf42247` 开头，门禁逐文件核对）；规则工具 v1.22.0（`proof/vendor/rvv_ptr_lower/`，`rvv_ptr_lower.py` sha256 `90b6d7ec…af510`，与仓库相同），**带 R58 开关 `--do-while-normalise`**，开关写在 ledger `tool.flags` 和 status.json 命令行里，循环不变量在 `while (1)` 之前的循环头。旧的 `manual-rewrites/01,02-*.patch` 不再需要（被 R58 取代，包内断言该目录不存在）。
- 证明：RVV VLEN 128/256/512 各 131 个 VC，x86 149 个，spec（`equivalent`）三个 VLEN 各 5 个，全部在本次运行中逐个证明并组装为 `Module Checked : VC_Correct`（含两条策略规则），对每个字段 `Print Assumptions`，只出现白名单内的公理（`CNotation.sizeof_*`、`functional_extensionality_dep`、`propositional_extensionality`、经典 Reals 公理、`eval_addr_expr` 及其同余公理、`addr_of_arrow_field` 等，均为已批准项；**没有 `addr_of_arrow_field_inv`**）。
- 门禁实际覆盖（均在 check.py 内真的重跑）：identity（精确文件清单、impl 等于 XNNPACK 867d5a34 的原文件、无中日韩字符）；lowering 重新生成并逐字节等于 `proof/lowered`；Coq 库与策略规则从源码编译；7 个单元 QCP 符号执行；调用闭包（两个 kernel 的每个被调函数要么在库头文件里有原文合同，要么是已证明的 `doz`）；合同相等（spec 单元中两个 kernel 的合同与证明 kernel 函数体时用的合同，空白归一化后文本逐字相等；spec 单元里的 `equivalent` 等于 `spec.c` 的文本）；B1 扫描（7 个 goal 文件 956 个 VC、0 个重复地址）；**库差分测试重跑**（RVV VLEN 128/256/512 各 213331 个用例、317 个操作、qemu 7.2 与 11.1.3 一致、0 个失败、28 个负控制；x86 113 个寄存器操作、321048 个观测、6 种构建 + 内存操作带保护页检查；本包用到的 7 个 RVV 指令与 6 个 x86 寄存器指令及 `x86_loadu_ps4`、`x86_store_ps` 都有观测，`qcp_p_copy_vfloat32m1_t`/`qcp_copy___m128` 是寄存器模型的复制，不是指令）；原版 kernel 的 C/QEMU 差分（有效域内数值相等；**NaN 边界下原版不等价被复现**：2946233 个数值不同的字）；非空性见证（三个 VLEN 各一条，`NonEmpty.v` 无 Axiom/Admitted）。
- 条件（登记在 `spec.c` 注释与 ledger）：`[VEKTO-C-035]`（min/max 非 NaN，已获批）、C-014、C-032；环境前提：frm=RNE，MXCSR 为 RNE、DAZ/FTZ 关，64 位无符号指针；方案 A（vl=4，不测性能）。
- 限制与说明：(1) 见证省略了参数结构体里 min/max 的两个 float 存储和入口函数的栈帧单元格（结构体字段地址在 QCP 的 Coq 逻辑里是未解释的项，给不出具体堆），记在 status.json `witness.atom_notes`；(2) `ledger.json` 钉住的 `check.py` 如果被改动就要重新运行 `dev/mkledger.py`（dev 工具，不在包内）；(3) 搬到别的目录运行时需要环境变量 `QCP_ENV_EXEC` 指向 `.local/qcp/env-exec.sh`（在仓库内则自动找到）；XNNPACK 来自 `$VEKTO_REPO/benchmark/XNNPACK`；(4) 第一次整包运行（r1）因为 Print Assumptions 的 `Axioms:` 标题行被当成公理而失败（解析器缺陷，已修），r2/r3 被配额停止中断；r4 是第一次完整通过的运行；(5) 无单次超过 2 小时的命令（最长 1470 s）。
- 需要监督者：复检（建议把 `pkg/` 复制到别处后运行同一命令）；`manual-rewrites/*.patch` 作废无需签字。

## 产物

- `PLAN.md`：完整计划（源与注册位置、目标思路 A/B、HVX 结论、intrinsic 清单、条件清单、可复用旧包、工作量与风险、待裁定事项）。
- `REQUEST-INTRINSIC.md`：库缺 3 个 x86 intrinsic（`_mm_set1_ps`、`_mm_load_ps`、`_mm_min_ps`）和 2 个 RVV m1 intrinsic（`vfmul_vv_f32m1`、`vfadd_vv_f32m1`，或改用 m2 则无需补）。
- `impl/f32-vmulcaddc-c4-minmax-sse-2x.c`：源原版，`cmp` 逐字节相同，sha256 `2524d857…fae2`。
- `evidence/lowering-dryrun/`：规则工具干跑输出；`logs/lowering-dryrun.log`。
- `probe/`：min/max 语义探针（x86 真机对 QEMU RVV，VLEN 128/256/512）。

## 关键发现

1. min/max 参数非 NaN 时，x86 与 RVV 数值上完全一致（只有 11 个 ±0 符号的比特差异，默认观察关系下相等）；`acc`、数据、weights 含 NaN 不需要条件。min 或 max 为 NaN 时有反例（`acc=1, min=NaN, max=2`：x86 得 2.0，RVV 得 1.0）。XNNPACK 在 `convolution-nhwc.c:925-939` 拒绝 NaN 的 min/max，所以建议用比 C-017 更窄的条件。
2. 源用 `mul` + `add`（无 FMA），目标要用 `vfmul` + `vfadd`，不能用 `vfmacc`。
3. RVV config 回退的 scalar 基线是 `c1__scalar_2x`，`channel_tile = 1`，weights 布局与 c4 不同；接入 XNNPACK 需要 config 加 RISC-V 分支（不在等价性范围内，记 ledger）。

## 命令、日志、重试

见 PLAN.md 附录。本轮没有失败重试，没有长时间后台任务，没有残留进程。没有使用 WebFetch/WebSearch。

## 下一步

监督者审 PLAN；获批且库补齐 intrinsic 后进入第二阶段（目标生成 → 差分测试 → 冻结 → spec/bridge → x86 与 RVV 证明 → `proof/check.py` 整包运行）。


---

# 第二阶段进展（监督者 11-13 放行后）

状态：**未完成（进行中）**。已完成：RVV 目标生成并冻结、差分测试、变异测试；正在做 QCP 整核证明。

## 已完成

1. **目标生成（RVV，方案 A，LMUL=1，`vl=4`）**：`impl/f32-vmulcaddc-c4-minmax-rvv-2x.c`，sha256 `363bdd71...16b`。第 1 次尝试即通过全部差分，无失败尝试。
   - 差分（`target-gen/run_diff.sh`，日志 `logs/difftest-try1.log`）：目标在 QEMU 7.2 与 11.1.3、VLEN 128/256/512、`rvv_ta_all_1s`/`rvv_ma_all_1s` 开关各两种下，对 RISC-V scalar c4 参考（`-ffp-contract=off`）逐比特相同（0 个不同），对 x86 SSE 源数值相等（4292 条记录、6622414 个字，比特不同 22331 个，**全部是 ±0 符号**，数值不同 0）；NaN 边界（C-035 之外）：2946233 个字数值不同，保留为原版不等价的主结果。
   - 变异测试（`target-gen/mutants.sh`，日志 `logs/mutants-try1.log`）：7 个变异（改 FMA、max/min 对调、尾部 vl=4、bias 偏移、scale/bias 对调、尾部少存一个 lane、丢 max）全部被检出。
2. **规则工具（v1.21.0）对 RVV 目标与 x86 源的 lowering** 均 0 rejection（`dev/lower/`、`evidence/lowering-dryrun/`）。
3. **Coq 规格** `dev/coq/VmcSpec.v`：观察关系（沿用 `same_value`/`mem_related`）、`ref_lane`、`vm_mem2`、`vm_vec`、`vm_final`。
4. **QCP 策略**（包内，已证明）`dev/strat/vmc.strategies`：undef→mixed、UInt 数组遗忘、两条 mixed 数组合并策略；证明 `dev/strat/vmc_strategy_proof.v` 编译通过。
5. 子任务（后台）：x86/RVV 单 lane 桥引理 `dev/coq/VmcLane.v`（`x86_lane_related`）由一个子 agent 证明。


## 11-14 续做进度（配额停止后恢复）

- 没有遗留的 qcp/coqc 进程（`ps` 确认）。库 v1.7.0（w40 维护）尚未发布，仍用 v1.6.6 加 dev 目录里的占位合同（`dev/gen_unit.py` 里的 `X86_MOCK`、`mock_rvv`；占位只在 dev，不进包）。
- **符号执行已全部通过（RVV VLEN128 与 x86 各一个单元，`Successfully finished symbolic execution`）：** RVV 131 个 VC（`dev/w128a7/qcp/unit_goal.v`），x86 149 个 VC（`dev/wx86a7/qcp/unit_goal.v`）。生成器 `dev/gen_unit.py`（工作版本备份 `dev/gen_unit.WORKING-a7.py`）。
- **QCP-006 命中**（外层 do-while、内层带 Inv 的 for、for 后接 `if`，符号执行 rc=139）。绕法与 W26 相同：在 for 与 `if (c != 0)` 之间插入无操作 `c = c;`。补丁在 `manual-rewrites/01-rvv-c-selfassign.patch`、`02-sse-c-selfassign.patch`（作用对象是规则工具输出）。**待人工审核，用户签字前本包不能算完成**；等价说明与差分稍后补成 `.md`。
- 为通过 QCP 的 Inv 部分求解（求解器只能证线性/原子化的纯事实，不会替换函数应用内部的等式），发现并采用的写法（供其他 worker 参考）：循环不变式里的幽灵量要么由显式数组参数的合一绑定（`vm_mem2(…, p, jd, jd)`），要么只依赖程序变量值；不能在 Inv 里同时给出互相定义的等式（会成环）；Assert 的数组用 `Lm` 变量加不透明命题 `vm_st(Lm, …)`，避免整数组对整数组的显式不匹配（QCP 段错误）。

## 11-14 VC 证明进度（RVV VLEN128 单元 `dev/w128a7`）

- 通用 VC 求解 tactic `vsolve0`（`dev/coq/VmcTac.v`）已就绪：safety 27、doz 3、全部 `partial_solve`（含 `_pure`）VC 通过（每个 VC 单独编译，6–40 s）。
  关键点（供其他 worker 参考）：本环境里 `lia` 不看穿 `/`、`mod`、`÷`、`%`，需要 `Z.div_mod_to_equations`，且 `Z.quot/Z.rem` 要先改写成 `Z.div/Z.modulo`（非负前提）；
  `rows`×`stride` 的乘积要手工补非负事实（`vnl`）；`vm_alias` 要按两种情形拆开（`valias`）；`UIntArray.full` → `undef_full` 用 `UIntArray.full_to_undef_full`（`vfu`）；
  `Z.shiftr c 2` 要改写成 `c / 4`（`vshr`）。match 模式里不能直接写 hypothesis 变量名，要作为 `constr:(...)` 参数传入；"已有则不再加" 的守卫用 `assert_fails (assert (...) by assumption)`。
- 剩余：`entail_wit_*`（16 个）与 `return_wit_1`，需要窗口拆合引理（`window_merge`）、`g_mem_write0/1/alias`、`vm_vec` 的逐 lane 引理。进行中。

## 11-14（续）RVV VLEN128 单元进度：122/131 个 VC 已由脚本证明

- 当前单元 `dev/w128a10`（`dev/gen_unit.py` 生成，QCP 符号执行成功；x86 单元 `dev/wx86a10` 同步生成，尚未证明）。
- 证明脚本：`dev/prove.py`（每个 VC 单独编译，`--only` 过滤）、`dev/gen_tactics.py`（把每个 VC 的 tactic 汇总成 `dev/tactics.default`，`VPREM/VULN/VSOLVE/VSOLVE1` 宏由 `dev/macros.py` 展开）、`dev/coq/VmcTac.v`（通用 tactic）、`dev/coq/VmcStep.v`（两次 store 的分离逻辑步引理 `step_s0/step_s1`、寄存器内容 = `vm_vec` 的引理 `vm_vec_comp`、`alias_facts`）。
- 已通过：safety、doz、全部 `partial_solve`、`entail_wit_1_1/1_2/2/3/4/5/6/11`、`return_wit_1`（共 122 个，日志 `logs/prove-a10-r1.log`；该次运行期间还在改 tactic 库，最后的回归要在整包 `check.py` 里重跑）。
- 未通过：`entail_wit_7`、`8`（尾部 tile，与 3/4 同构）、`9_1..9_4`（外层循环收尾：`unsigned_last_nbits` 回绕、`vdivs`、`vm_doz/vm_pos` 的情形拆分）、`10_1/10_2`（外层循环回到循环头）。tactic 草稿在 `dev/t9e.tac`、`dev/t10.tac`，目前的瓶颈是失败的 `lia` 在大上下文里很慢（每个 VC 要 >10 分钟），需要先把上下文规范化一次再逐目标证明。
- 本轮发现的单元修正（由证明驱动，都是规格里补全的**不变量/前提**，不弱化结论）：store 位置的 Assert 要带 `16 <= c && jd + 4 <= cf`（主体）；Require 里补地址非负 `0 <= input/output/weights`（指针在 QCP 中是无符号 64 位，VC 里没有这条就推不出 `unsigned_last_nbits` 不回绕）；地址上界改为精确字节数（`output + (N + 2*osf) <= 2^64`，之前多乘了 4，是更强的前提，已纠正）。
- 经验（给其他 worker）：本环境 `lia` 不看穿 `/`、`mod`、`÷`、`%`，需 `Z.div_mod_to_equations`，`Z.quot/Z.rem` 要先改写；`destruct (a <? b) eqn:E` 会同时改写所有含该比较的假设；match 模式里不能直接写 hypothesis 变量名；`rewrite ... in *` 在没有出现处会失败；`repeat match` 内失败的实例会被反复重试，造成二次方的慢证明；`valias`/`vnl` 这类每个前提都重做的预处理要尽量只做一次。

## 11-14（续 2）RVV 三个 VLEN 的 VC 证明进度

- 当前单元：`dev/w128a12`、`dev/w256a11`、`dev/w512a11`（RVV，LMUL=1，`vl<=4`），`dev/wx86a12`（x86）。符号执行都成功（RVV 单元 ~120 s）。
- **VLEN 256 / 512：除 8 个难 VC 外全部通过（123/123，日志 `logs/prove-256a11-r1.log`、`logs/prove-512a11-r1.log`）；VLEN 128：除 `entail_wit_7`、`9_3`、`9_4`、`10_1`、`10_2` 外全部通过**（`logs/prove-a11-r1.log`、`logs/prove-a12-hard.log`）。`entail_wit_8`、`9_1`、`9_2`、`10_1`、`10_2` 已由脚本通过（`10_x` 在 a11 上通过，a12 上重跑中）。
- **证明驱动的外层不变量修正（重要，请监督者审）：** 外层 `do { ... } while (rows != 0)` 不变量 FIN_OUT 里 `i1 == input + (EO + vm_pos(vm_doz(rows, EO))) * isf` 对 `rows` 恰为 2 的最后一轮**不成立**（`if (rows < 2) {i1 = i0}` 在循环体顶部用旧的 `rows` 判断，回到循环头时 `i1` 实际是 `EO + (1 - a_old)` 行，`rows` 为 2 时是 `EO + 1` 行，而不是 `EO`）。已改成 `vm_pos(vm_doz(rows + 1, EO))`（`i1`/`o1` 两处），这是对程序真实行为的更正，不改变规格结论；循环退出时 `i1/o1` 已经是死值。另外外层不变量补了对齐事实 `o0 == output + (o0 - output)`（指针差按元素取整，不加这条就推不出 `o0` 的字节值）。
- Require 里补的地址前提（不弱化）：`0 <= input/output/weights`，地址上界改为精确字节数。这些是 QCP 对 64 位无符号指针的建模事实，写进 ledger 的"建模前提"。
- 通用 tactic 与引理在 `dev/coq/VmcTac.v`、`dev/coq/VmcStep.v`；新增：`vD`（带化简的 `Z.div_mod_to_equations`，去掉平凡的蕴含，不然 lia 会按情形爆炸）、`vclq`（清掉 `p = (rows_pre - rows) ÷ 2`、`jd = (channels_pre - c) ÷ 4` 这类冗余定义式）、`vpd/vpdh`（`vm_pos/vm_doz` 的比较情形拆分）、`vsolve3`（纯目标与空间目标分开处理，纯目标不再试空间那一串慢失败的备选）、`vdivs_eq/vdivs_two/vdivs_exact`（`vdivs` 的求值）。
- x86：`wx86a11` 上除 `entail_wit_*` 外 118/123 通过（`partial_solve_wit_13`、`35` 及其 pure 超时，待查）；27 个 `entail_wit_*` 尚未开始（x86 尾部有 2 lane / 1 lane 两级分支，比 RVV 多）。

### 里程碑（11-14，晚）：RVV VLEN128 单元 131/131 个 VC 由脚本逐个编译通过
- 单元 `dev/w128a12`；日志 `logs/prove-a12-full.log`（`passed 131 / 131`，每个 VC 单独 coqc，timeout 3000 s，`prlimit --as=32GiB`）。证明脚本 `dev/prove.py` + `dev/tactics.default`（由 `dev/gen_tactics.py` 生成）。VLEN256/512 的全量运行见 `logs/prove-256a12-full.log`、`logs/prove-512a12-full.log`。
- 这仍是"开发期"结果：用 dev 里的占位合同（`X86_MOCK`、`mock_rvv`）而不是库 v1.7.0；`proof/check.py` 整包尚未组装。
- x86：`dev/wx86a13`（修了 `_mm_load_ps(w + 4)` 的 `where i = (w + 4) - weights@pre` 括号：之前 `w + 4 - weights@pre` 被解析成 `w + (4 - weights@pre)*sizeof`，索引表达式是错的，会让 VC 的含义不对）。x86 通用引理 `dev/coq/VmcStepG.v`（任意值函数的两次 store 步）、`VmcStepX.v`（x86 寄存器链 `vx_vec_comp`、store/movehl lane 引理）、观察关系 `VmcObs.v`（`vx_final_related`：每个写入的 cell 数值相等或同为 NaN，padding cell 两侧都未写）。

## 11-14（续 3）状态快照：RVV 三个 VLEN 全部通过；x86 剩 16 个 entail

- **RVV（LMUL=1，`vl<=4`，占位合同）：VLEN 128 / 256 / 512 各 131/131 个 VC 由脚本逐个编译通过**（单元 `dev/w128a12`、`dev/w256a12`、`dev/w512a12`；日志 `logs/prove-a12-full.log`、`logs/prove-256a12-full.log`、`logs/prove-512a12-full.log`，每个 VC 单独 coqc、timeout 3000 s、`prlimit --as=32GiB`）。
- **x86（SSE，X-C 形式）单元 `dev/wx86a14`（149 个 VC）：** 除下列 16 个 `entail_wit_*` 外已通过：`7`、`9_1`、`9_2`、`10_1`、`10_2`、`11_1..11_10`、`13`（`3`、`4`、`5`、`8` 已单独通过：`logs/prove-x86a14-r1.log` 加单独运行）。`7` 的 `unsigned_last_nbits` 尾部地址回绕还差一步，`10_x` 在跑。
- x86 单元修正（由证明驱动）：`_mm_load_ps(w + 4)` 的 `where` 要写成 `i = (w - weights@pre) + 4`；`i = w + 4 - weights@pre` 会被 QCP 当成 `w + (4 - weights@pre)*sizeof`，索引是错的（旧版 x86 单元的这个 VC 含义不对，已废弃）。
- 观察关系 `dev/coq/VmcObs.v`：`vx_final_related`（`mem_related (vx_final ..) (vm_final ..)`，只依赖 `lo/hi` 非 NaN），`Print Assumptions` 只出现标准库的经典公理。
- 工具链（供后继 worker）：`dev/gen_unit.py`（生成单元，`WORKING-a*.py` 是各版快照）、`dev/both.sh`/`rvv_other.sh`（QCP）、`dev/prove.py` + `dev/gen_tactics.py` + `dev/gen_xtactics.py`（逐 VC 证明脚本，RVV 用 `K_`、x86 用 `X_` 前缀）、`dev/ctxdump.sh`/`rs.sh`/`dbg_tac.py`（调试）。QCP 本身可复现；整包 `proof/check.py`、`spec.c`、bridge、ledger、内在函数差分测试都**尚未组装**，且要等库 v1.7.0 发布后才能换掉占位合同。
- 剩余工作（按优先级）：(1) x86 的 16 个 entail（尾部 2 lane / 1 lane 分支，`c & 8`、`c & 4` 的位测试已有引理 `land8_pos/neg`、`land4_pos/neg`，窗口与 lane 引理 `step_g0/g1`、`store1_ghost`、`x86_store_vx`、`vx_vec_comp` 已有）；(2) 库 v1.7.0 到位后换掉占位合同并重跑三个 VLEN 与 x86；(3) spec.c / bridge / comparator 单元、witness、ledger、`check.py`（模板见 `build/e1-codex-20261111/c14-f32-vrndne/work/pkg/proof/check.py`）；(4) 内在函数差分测试（x86 真机、RVV QEMU 7.2/11.1.3）；(5) manual-rewrites 的 .md 说明和 QEMU 差分；(6) 原版 NaN 边界不等价在 C/QEMU 级复现；(7) 最终 REPORT。

## 11-14（续 4）spec 单元通过；x86 全部 entail 已写出

- **spec 单元（`dev/gen_spec.py` 生成，三个 VLEN 各一份 `dev/w128spec`、`w256spec`、`w512spec`）：** `equivalent` 先调用 x86 SSE kernel（输出 `output_x`），再调用 RVV kernel（输出 `output_r`），两次调用都用**逐字取自已证明单元的合同**；`Require` = 两个 kernel 前置条件的纯部分之并（即输入域，含 `[VEKTO-C-035]`：`vm_nn(lo) && vm_nn(hi)`、x86 的 `weights % 16 == 0`、两个输出的地址上下界、行/列步长条件），`Ensure` = `mem_related(vx_final(..), vm_final(..))` 加各资源。QCP 符号执行成功；5 个 VC 由脚本通过（`equivalent_return_wit_1` 用 `vx_final_related` 引理，两个 `partial_solve` 对是两次调用的前置条件）。三个 VLEN 都是 5/5。日志：`dev/w128spec/proofs`、`w256spec/proofs`、`w512spec/proofs`。
- **x86 单元 `dev/wx86a14`：** 27 个 `entail_wit_*` 的 tactic 都已写出并**逐个单独**通过（3、4、5、7、8、9_1、9_2、10_1、10_2、11_1..11_10、13、1_1、1_2、2、6、12_1、12_2；见 `logs/` 与各次后台输出）；整单元全量运行 `logs/prove-x86a14-full.log` 进行中。新增了 `x86_final` 链引理、`land8/land4` 位测试引理（`c & 8`、`c & 4` 在 `c = 4m, 1 <= m <= 3` 上的取值）、`store1_ghost`（movehl 之后单 lane 的存储）。
- 关键坑（给后继 worker）：`Exists` 失败不一定是见证值类型问题，要先看目标的右端是不是 `orp`（`||`），是的话先 `Left.`/`Right.`；`replace (cf - 1) with jd` 要放在 `replace (cf - 1 - jd) with 0` 之后；`sep_apply` 的左端要和引理实例**语法一致**（`(cf - 1) + 1` 要先改成 `cf`），否则目标会剩一个 `cancel` 无法关闭的空间目标，然后 `entailer!` 会无限运行（这是之前 `10_x` 卡住 50 分钟的原因）；`assert_fails (match … context …)` 在本环境里行为不可靠，用 `lazymatch … fail | _ => idtac` 代替。
- 下一步：等 `prove-x86a14-full.log` 结束；换占位合同（等库 v1.7.0）；组装 `proof/check.py`（模板 `build/e1-codex-20261111/c14-f32-vrndne/work/pkg/proof/check.py`）、ledger、内在函数差分测试、witness、manual-rewrites 说明、原版 NaN 边界不等价的 C/QEMU 复现。

### 里程碑（11-14，傍晚）：开发期证明链完整闭合（占位合同）
- **RVV 三个 VLEN 各 131/131**（`dev/w128a12`、`w256a12`、`w512a12`），**x86 149/149**（`dev/wx86a14`，`logs/prove-x86a14-full.log`），**spec 三个 VLEN 各 5/5**（`dev/w{128,256,512}spec`）。即：在 dev 占位合同下，`equivalent`（两个 kernel 在同一输入上的输出逐 cell 满足"数值相等或同为 NaN"，`lo/hi` 非 NaN 为前提 `[VEKTO-C-035]`）的整条 QCP+Coq 证明链已逐 VC 编译通过。
- 但这还不是交付：(a) intrinsic 合同是占位（`X86_MOCK`/`mock_rvv`，库 v1.7.0 未发布），换成库合同后单元要重新生成并重跑；(b) 没有 `proof/check.py` 整包门禁、没有 ledger、没有 intrinsic 差分测试的门禁内重跑、没有门禁内复现原版不等价；(c) 没有 witness；(d) manual-rewrites 的 .md 说明与 QEMU 差分还没写；(e) 没有做 Print Assumptions 门禁（单个引理 `vx_final_related` 的 `Print Assumptions` 只有标准库公理）。这些在下一轮做。

## 条件、前提与限制（供审；与 spec 中的 Require 一一对应）

条件（登记到 spec.c 时用 `[VEKTO-C-xxx] candidate`）：
- **[VEKTO-C-035]（已获批）** `min`、`max` 都不是 NaN（`vm_nn(lo) && vm_nn(hi)`）。依据：XNNPACK `convolution-nhwc.c:922-942` 的运行时检查（不是 assert），类别"XNNPACK runtime enforced"。`acc`、`input`、`weights` 里可以有 NaN，不加条件，观察关系"数值相等或同为 NaN"。
- **C-014**（output 与 input/weights/另一个 output 不重叠）：由分离逻辑的 `*` 表达；两个 kernel 都带 `restrict`。
- 过读窗口（C-032 族，`XNN_EXTRA_BYTES`）：input 区域写成 `(rows-1)*isf + 4*nt` 个 float（最后一行读到整 tile，越过 `channels` 的部分不会被存储，值任意）；padding 没有初始化要求。
- 建模前提（不是对用户输入的假设，列入 ledger 的"环境/建模前提"）：weights 打包布局（每 4 个通道 8 个 float：4 个 scale 后 4 个 bias，`Zlength W = 8*nt`，`nt = ceil(cf/4)`）；x86 需要 `weights % 16 == 0`（`_mm_load_ps` 对齐）；指针是无符号 64 位且不回绕（`0 <= input/output/weights` 与 `ptr + 字节数 <= 2^64`）；`rows != 0`、`channels != 0 && channels % 4 == 0`；步长 `input_stride = 4*isf`、`output_stride = 4*osf` 且 `cf <= isf`、`cf <= osf`；`rows`、`cf`、`isf`、`osf` 不超过 `2^60`；RVV：`vsl_ok(N, vf)`（`vsetvl` 的三段非确定模型，尾部任意）。环境：x86 MXCSR 为 RNE、DAZ/FTZ 关闭；RVV `frm = RNE`。
限制：
- **方案 A：每个 tile 用 `vl = 4`（LMUL = 1），VLEN 256/512 只用 4 个 lane**，没有测性能；方案 B（VLEN 相关的 vl）留到以后。尾部 tile 用 `vsetvl(c >> 2)`（1..3 个 lane）。
- 浮点语义：最终观察关系对 ±0 不区分符号（`fp32_eq`），NaN 与 NaN 相等；`lo/hi` 是 NaN 时 x86（`maxps/minps` 返回第二操作数）与 RVV（`vfmax/vfmin` 返回非 NaN 操作数）不等价，这是原版的真实差异，登记为条件 C-035，门禁要在 C/QEMU 级复现（`target-gen/run_diff.sh` 的 `nanbounds` 模式已有结果）。
- 目标用 `vfmul` + `vfadd`（不用 `vfmacc`），与源一样两次舍入。
- **QCP 发现：** 本流程新踩的 QCP/Coq 行为已写进 `dev/` 注释和本报告的各节；已知 QCP 缺陷 QCP-006（do-while + for + if 的段错误，用 `c = c;` 绕开，`manual-rewrites/01..02-*.patch`，待审与签字）。
- B1 扫描：`python3 build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py <goal files>` 对 RVV 三个 VLEN、x86、spec 的所有 `unit_goal.v` 均为 0 个重复地址 VC（命令与结果见 `logs/b1-scan.log`）。

## 11-14（夜，续）整包门禁 `pkg/proof/check.py` 已写出，第一次整包运行进行中

- 包目录 `work/pkg/`（v2 结构）：`impl/`（两个原文件逐字节）、`spec.c`（只含 `equivalent`，条件 C-035/C-014/C-032 用 `[VEKTO-C-xxx] candidate` 注释，`VLMAX_E32M1` 由门禁按 VLEN 代入）、`spec/observation.v`（观察关系 `same_value/opt_related/mem_related`）、`contracts/unified/`（库 v1.7.0 逐字拷贝，门禁逐文件核 SHA256SUMS，`SHA256SUMS` 的 sha256 以 `bcf42247` 开头）、`proof/vendor/rvv_ptr_lower/`（规则工具 v1.22.0 的拷贝，sha256 `90b6d7ec…af510`，与仓库版本相同）、`proof/lowered/`（工具输出，门禁重新生成后逐字节比较）、`proof/lib/`（gen_unit/gen_spec/vcprove/gates/witness_gate/intr_difftest/scan_goal）、`proof/coq/`、`proof/strat/`、`proof/tactics/`、`proof/witness/NonEmpty.v`、`target-gen/`、`ledger.json`（`dev/mkledger.py` 生成）。
- `manual-rewrites/` 不再属于包（R58 取代；包内断言它不存在）。命令行里的 R58 开关 `--do-while-normalise` 记录在 ledger 的 `tool.flags` 和 status.json 的命令列表里。
- 门禁：identity（49 个文件精确清单 + 库逐文件 + XNNPACK 原文件相等 + 无中日韩字符）、tool/lowering（固定版本的工具在两个原文件上重跑，输出逐字节等于 `proof/lowered`）、Coq 库从源码编译（库、observation、Vmc 库、两条策略规则）、7 个单元的 QCP 符号执行、调用闭包（被调函数要么在库头文件里有原文合同，要么是 `doz`）、合同相等（spec 单元里两个 kernel 的合同与 kernel 被证时的合同文本逐字相等，`spec.c` 的 `equivalent` 与 spec 单元一致）、B1 扫描、库的差分测试重跑（RVV 三个 VLEN、x86 六种构建；覆盖本包用到的全部指令）、两个原始 kernel 的 C/QEMU 差分（有效域内数值相等；NaN 边界下原版不等价被复现）、非空性见证（三个 VLEN 各一条）、所有 VC 逐个证明后组装 `Module Checked : VC_Correct`（含两条策略规则）并对每个字段 `Print Assumptions`。
- 见证里省略了两类原子（参数结构体里的两个 float 存储和入口函数的栈帧单元格），原因（结构体字段地址在 Coq 逻辑里是未解释的项）写在 `witness_gate.py` 和 status.json。
- 运行：`python3 pkg/proof/check.py --jobs 32 --run-dir work/runs/r1`（日志 `logs/check-r1.log`，每个命令的日志在 `runs/r1/logs/`）。库差分测试单独试跑过：RVV VLEN128 一次 406 s、317 个操作 0 个失败。
