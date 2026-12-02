# W18 报告：QCP 2.1.4 缺陷 B1（按值结构体参数 + `where v=&x`）审计

状态：**完成（第 3 轮终稿）。** 全部负对照已跑完；后台无残留 coqc/qcp。
所有路径相对 `w18-qcp-byvalue-audit/work/`；`W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106`。

## 0. 结论（一句话）

B1 已用 20 个 ≤20 行的最小复现刻画清楚：**按值结构体参数的调用后，被调函数 Require 里的原子不会被消耗，仍留在调用后状态里**；只要 Require 含堆资源（`undef_data_at(p)`/`store(p,old)`），或 Ensure 又重述了结构体字段，调用后的 LHS 就出现同一地址上的重复 `|->`（或 `|->` 与 `|->_` 并存），该 LHS 在 Coq 里可证 `False`，之后所有 VC 空真。对全部已批准/进行中的包做了 VC 扫描和被调合同分类：**E3-33（W04）、E3-22（W02）、W17、W09 x86、W06、W08、W07 的最终包均不受影响**；受影响的只有未批准的 W13、W14、W15 的开发树（`xnn_storeu_f32`/`xnn_store_tail_f32`/`load_tail_reduce_minmax_f32`）。负对照：E3-33 的两个错误规格、E3-22 的三个错误规格均被原证明拒绝，未修改规格的对照（OK）两者都通过；建议维持 E3-33 与 E3-22 的批准状态。

## 1. B1 的精确触发条件

被调函数有按值结构体形参 `V v`，调用处必须写 `/*@ where v=&vy */`（不写则 QCP 报 "with variable not instantiated"，c7）。QCP 把 `v` 绑定到 `&vy`，实例化被调 Require 的原子，**但这些原子在调用后没有从状态里扣掉**，被调 Ensure 的原子再加进去。

| 用例 | 被调合同 | 调用形式 | 调用后 LHS（来自 `repro/b1/atoms.txt` 第一个 safety_wit） | 判定 |
|---|---|---|---|---|
| c1_pure | Require 仅 `v` 的字段；Ensure 仅 `__return` | `r = f(vy) where v=&vy` | vy.s0、vy.s1 各 1 份 | 良性（与 C 值语义一致：调用方保留自己的字段） |
| c1c_pure_twice | 同上 | 连续调两次 | 各 1 份 | 良性 |
| c1d_decl_pure | 同上 | `int r = f(vy)` 声明形式 | 各 1 份 | 良性 |
| **c1b_pure_restate** | Require 仅字段；**Ensure 重述字段** | 同上 | **vy.s0、vy.s1 各 2 份**（`|-> x0` 重复） | **B1（字段重复）** |
| **c1e_pure_restate_twice** | 同上 | 连调两次 | rc≠0：`Prefill Evaluation failed: Find error in Precondition for function call`（第二次调用，字段已重复，前置条件切不出） | **B1，表现为"第二次调用失败"** |
| **c2_heap_undef** | Require `undef_data_at(p)` + 字段 | `f(output, vy) where v=&vy` | `output_pre |-> x0` **与** `output_pre |->_` 并存；字段 1 份 | **B1（陈旧 `|->_`）** |
| **c2b_heap_undef_restate** | 同上 + Ensure 重述字段 | 同上 | `output_pre |-> x0`、`output_pre |->_`，字段 2 份 | **B1** |
| **c2c_heap_store** | Require `store(p,z)` | 同上 | `output_pre |-> x0` **与** `output_pre |-> z` | **B1（陈旧旧值，两个 `|->` 在同一地址）** |
| c2d_decl_heap_undef | 同 c2，声明形式 | `int v = ..` | 同 c2 | B1 |
| c2e_heap_undef_local | 同 c2，实参是局部结构体 | | 调用后 `output_pre |-> 1` **与** `output_pre |->_` 并存，vy.s0、vy.s1 各 1 份（`caller_safety_wit_3`）；调用前是 `UndefStructPred(&vy)` 再逐字段拆开 | B1（与 c2 同） |
| **c2f_heap_undef_twice** | 同 c2 | 连调两次 | rc≠0：同上 `Find error in Precondition for function call`（第二次调用） | **B1，"第二次调用失败"** |
| c3_assign_back | Require 仅字段；Ensure 仅 `__return` 字段 | `vy = g(vy) where v=&vy` | vy.s1 |-> x0、vy.s0 |-> x1（只有新值，1 份） | 良性 |
| c3b_assign_back_twice | 同上 | 连续两次 | 1 份 | 良性 |
| c3c_assign_to_other | 同上 | `vz = g(vy)` | vz 新值 + vy 原字段 | 良性 |
| **c3d_assign_back_heap** | Require 含 `undef_data_at(p)` | `vy = h(output, vy)` | rc≠0：`cannot establish the memory requirements for record assignment`，残余里带 `dup_data_at_error(output_pre)` | **B1，赋值形式直接失败** |
| c4_ptrparam | 形参是 `V* v`，无 `where`，Ensure 重述字段 | `f(output, &vy)` | 字段各 1 份，`output_pre |-> x0` 1 份 | 干净（指针参数是正确写法） |
| c5_scalar_noStruct | 标量按值 | | 干净 | 不触发 |
| c6_ptr_where | 指针形参 + `where a=a` | | 干净 | 不触发 |
| c7_no_where | 按值结构体，不写 where | | rc≠0："with variable not instantiated" | where 是强制的 |

**触发条件（充要，观察所得）：** 被调函数有按值结构体形参，且满足下列任一：
1. Require 含堆原子（`undef_data_at(p,..)`、`store(p,..,old)`，p 为指针形参），
2. Ensure 重述按值参数的字段（`store(&(v.sN),..)`）。

仅含"Require 只有字段、Ensure 只有 `__return` 字段"的被调函数（PURE）不触发。`x = f(x)` 与 `V z = f(x)` 在 PURE 合同下干净；带堆 Require 时赋值直接以 `dup_data_at_error` 失败（c3d）。

**为什么会空真（`repro/b1/false_post.sh`，c2x_false_post）：** QCP 为 `dup_data_at_error` 生成 `x := “False”`，`StoreAux` 里的 `dup_undef_store_int`、`store_int_undef_store_int` 使 `(p |-> x0) ** (p |->_) |-- False` 可证。在 c2x 里据此证出了一个**错误的**后条件（`dup_lhs_false` 一条：`sep_apply store_int_undef_store_int. sep_apply dup_undef_store_int. entailer!.`），coqc rc=0，`Print Assumptions` 只有 `functional_extensionality_dep`。即：LHS 一旦含重复地址，对该 VC 之后任何结论都是可证的。

**与 W04、W13 报告的一致性：**
- W04 记录的"结构体被调用消耗（`dev/neon/bugs/struct_param_not_returned.c`）"与 W13 记录的"陈旧残留（`blockers/neon-byvalue-store/`）"**并不矛盾，是同一机制的两种表象：Require 原子被保留，没有消耗**。W04 看到的"第二次调用失败/结构体没还回来"来自 c1e/c2f 型：首次调用留下的重复/陈旧原子使第二次调用的 `**` 切分失败；W13 看到的是陈旧原子本身。W04 的原复现现已无法解析（`v@pre.s0` 在被调 Ensure 里报 "Cannot take the address of an rvalue"），所以我在 `repro/r0/` 重跑了 W13 的 `repro.c`，复现了重复原子。
- W13 称"W02 用指针参数所以没事"只对 store 函数成立：E3-22 单元确有 13 个按值结构体被调函数带 `where`，但其合同全是 PURE，扫描无重复，结论（不受影响）仍成立。

## 2. 逐包审计

方法：(a) `tools/callsites.sh` 数 `where x=&y` 调用注解（`logs/callsites.txt`）；(b) `tools/classify_all.sh` 把被调合同分为 HEAP / RESTATE / PURE（`logs/classify.txt`）；(c) `tools/scan_all.sh` 扫描 `*_goal.v` 中每个 VC 的 LHS，报告同一地址上 ≥2 个点到原子、或 `UndefStructPred(&x)` 与 x 的字段并存（`logs/scan/<worker>.txt`，汇总 `logs/scan/_totals.txt`）；(d) 空真证明：扫描 0 重复即无此类 LHS，不需逐条查矛盾前提。

| 包 | 最终包 goal 文件/VC | 最终包重复 | 开发/探针树 | 被调合同分类 | 判定 |
|---|---|---|---|---|---|
| W04 E3-33（`rechecks/w04-run03`，已批准） | 310 文件 / 5035 VC | **0** | 0 | 4 个按值结构体函数，全 PURE | **不受影响** |
| W02 E3-22（`rechecks/w02-e3-22`，已批准） | 46 / 13055 VC / 254181 原子 | **0** | `probe/` 17 个 VC | 13 个按值结构体函数，全 PURE | **不受影响** |
| W17 rminmax family | 40 文件 | 0 | 0 | 2 个，全 PURE | 不受影响 |
| W09 f32-velu x86 | 62 文件 | 0 | 0 | 15 个，全 PURE | 不受影响 |
| W06 x8-lut | 8 文件 | 0 | 0 | AVX2 scratch 14 个全 PURE；RVV 无 where 按值结构体 | 不受影响 |
| W08 f32-ibilinear | 43 文件 | 0 | 42 个 VC（`probe/ssefe/t3/*`、`sse/probe/o_*`） | 最终包 RVV；SSE 最终 kernel 0 个 | 最终包不受影响；SSE 探针受影响但不在最终包 |
| W07 qs8-vprelu | 13 文件 | 0 | 10（`probe/w10/k3f,k4f`） | 无 where 按值 | 最终包不受影响 |
| W10 f32-vsigmoid | 44 文件 | 0 | 0 | 最终源无 `where x=&` | 不适用（无触发点） |
| W03 HVX | 27 文件 | 0 | 0 | 最终源无 `where x=&` | 不适用 |
| W12 vclamp / W16 qs8f32cvt | 无最终 goal 文件 | n/a | 0 | 无 | 不适用 |
| W19 vexp | 无 goal 文件 | n/a | n/a | n/a | **未确定**（尚无 QCP 产物） |
| **W13 vtanh** | 1 文件 / 12 VC / 0 原子 | 0 | `dev/coq/Unit`、`dev/unitA`、`dev/probe*`、`blockers/`：87 个 VC | `xnn_storeu_f32`、`xnn_store_tail_f32` 为 HEAP+RESTATE（where 调用 5+1 处） | **受影响（进行中）** |
| **W14 f32-rmax** | 无最终 goal | n/a | `dev/coq/RmaxNeon`、`dev/n/out`：2 个 VC | `load_tail_reduce_minmax_f32` 为 HEAP；末尾调用 `…where vmax=&vmax0,…` | **受影响（进行中）**：`xnn_f32_rmax_ukernel__neon_u16_acc4_return_wit_1`（`W/w14-e3-f32rmax/work/dev/coq/RmaxNeon/kernel_goal.v:2187`）LHS 含两份 `output` 和两份 `FloatArray.full input`，该 VC 空真 |
| **W15 vcopysign** | 无最终 goal | n/a | `dev/q3`、`dev/q4`：26 个 VC | `xnn_storeu_f32`、`xnn_store_tail_f32` 为 HEAP | **受影响（进行中）** |

注：W13/W14/W15 的"受影响"指其开发树里的 QCP 输入使用了 HEAP 合同的按值结构体被调函数，扫描在这些 goal 里找到重复地址；它们都没有批准，也没有以此得出 Qed 结论。

## 3. 建议（批准状态）

1. **E3-33（W04）：维持批准。** 最终 goal 5035 个 VC 扫描 0 重复；4 个按值被调合同全为 PURE；负对照两个错误规格均被原证明拒绝。
2. **E3-22（W02）：维持批准。**负对照 A/C/B 三个错误规格均被原证明拒绝（`both_manual.v` rc=1），OK 对照 97/97 通过。最终 goal 13055 个 VC 扫描 0 重复；13 个按值被调合同全为 PURE。
3. **补充要求（写入监督者清单）：** 所有使用按值结构体 + `where` 的 QCP 输入，批准前必须过 `tools/scan_goal.py`（0 重复），并确认被调合同分类为 PURE。含堆写的 store/tail 类函数改用**指针形参**（如 W02 的做法，c4 干净），或不要在 Require 里放堆原子。
4. W13、W14、W15 当前开发树在修正前不得作为证据；W19 在产出 goal 后补扫。
5. 向 QCP 上游报告 B1（`repro/b1/c2_heap_undef.c`、`c1b_pure_restate.c` 可直接用）。

## 4. 工具与限度

- `tools/scan_goal.py`：只比较**文本规范化后相同**的地址表达式；不展开数组谓词、用户谓词（如 `FloatArray::full`、`store_array`）重叠；因此"0 重复"不等于"无任何资源重叠"，只覆盖 B1 的特征形态（重复点到原子、`|->` 与 `|->_`、`UndefStructPred` 与字段）。
- `tools/classify_decls.py`：基于文本和正则，假设合同已经预处理（QCP 输入）；按值结构体判定靠 `typedef struct{..} T;` 名和 `where x=&` 的变量名，宏展开后的合同未处理。
- `callsites.sh` 排除 `scratch/dev/probe/runs` 等目录，所以"最终包"的划分是按目录名启发式的。
- coqc 每个文件遇到第一个错误即停止，所以负对照里记录的失败 lemma 是第一个，不一定是唯一的。
- 未修改 QCP 和规则工具；W04 的原复现因 QCP 对 `v@pre.s0` 的报错已无法解析，改用自己的等价复现。

## 5. 负对照

做法：把包复制到 `nc/`，改规格成错误结论，用 QCP 重新生成 goal，**原证明文本不改**原样编译。

### 5.1 E3-33（W04 s8-rmax NEON）`bash nc/e333/run.sh <OK|A|B>`

| 变体 | 修改（`nc/e333/v*/spec.diff`） | 结果 | 日志 |
|---|---|---|---|
| A | kernel Ensure `rmax_values(Init,batch@pre,A)` → `… + 1` | **coqc rc=1**，`kernel_checked.v:316` `proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_return_wit_1` 证明未完成 | `logs/nc_e333_A.log`、`nc/e333/vA/coqc_checked.log` |
| B | 被调 `vmaxq_s8` 合同 lane s0 `zmax(a0,b0)` → `+1` | **coqc rc=1**，`kernel_checked.v:101` `proof_of_xnn_max_s8_return_wit_1` 证明未完成 | `logs/nc_e333_B.log`、`nc/e333/vB/coqc_checked.log` |
| OK（对照） | 无修改 | **coqc kernel_goal rc=0，kernel_checked（原证明）rc=0**（harness 能复现已批准结果） | `logs/nc_e333_OK.log` |

### 5.2 E3-22（W02 f32-vlrelu NEON u8 vs AVX u16）`bash nc/e322/all.sh A C B`

变体 A：AVX 侧 Ensure `lrelu_values(batch/4,A,c)` → `fp32_slice(0,batch/4,A)`（`nc/e322/vA/spec.diff`）；B：NEON 侧同样替换；C：被调 `_mm256_mul_ps` lane r0 `avx_mul(x0,y0)` → `avx_mul(x1,y0)`（错误 lane 位置）。原证明流程在重新生成的 goal 上重放：包里的 `gen_auto.py`+`chunks.py` 生成 96 个 `kproof_c*.v`，以及包里手写的 `both_manual.v`，全部原样编译（所有文件都编，哪怕有失败）。

| 变体 | 结果 | 首个失败 | 日志 |
|---|---|---|---|
| A | QCP rc=0，`both_exp_goal.v` rc=0；97 个证明文件中 96 个 rc=0，**`both_manual.v` rc=1**（原证明被拒绝） | `both_manual.v:449` `proof_of_xnn_f32_vlrelu_ukernel__avx_u16_return_wit_1` "Attempt to save an incomplete proof"（最终结论的 return_wit） | `logs/nc_e322_A.log`、`nc/e322/vA/results.txt`、`nc/e322/vA/logs/both_manual.log` |
| C | QCP rc=0，`both_exp_goal.v` rc=0；97 个中 96 个 rc=0，**`both_manual.v` rc=1** | `both_manual.v:349`（`proof_of_xnn_f32_vlrelu_ukernel__avx_u16_entail_wit_2`，循环不变式保持）`sep_apply Hin` "Unable to unify"：错误的 lane 位置使 `mul` 输出与不变式对不上 | `logs/nc_e322_C.log`、`nc/e322/vC/results.txt`、`nc/e322/vC/logs/both_manual.log` |
| B | QCP rc=0，`both_exp_goal.v` rc=0；97 个中 96 个 rc=0，**`both_manual.v` rc=1**（`proof files done: 97, failed: 1`） | `both_manual.v:244` `proof_of_xnn_f32_vlrelu_ukernel__neon_u8_return_wit_1` "Attempt to save an incomplete proof" | `logs/nc_e322_B.log`、`nc/e322/vB/results.txt`、`nc/e322/vB/logs/both_manual.log` |
| OK（对照，未改规格，`nc/e322/after.sh` 在 B 之后运行） QCP rc=0，`both_exp_goal.v` rc=0；**97 个证明文件全部 rc=0**（`proof files done: 97, failed: 0`），harness 能复现已批准结果 | — | `logs/nc_e322_OK.log`、`nc/e322/vOK/results.txt` |

说明：三个错误规格下，96 个自动生成的 `kproof_c*.v` 仍然通过，失败只出现在手写的 `both_manual.v`，且每次都落在与被改处直接相关的 VC：A→AVX 最终 `return_wit_1`；B→NEON `return_wit_1`；C→AVX 循环不变式 `entail_wit_2`。即证明会被错误结论拒绝，没有走空真路径（扫描显示这些 goal 无重复地址 LHS）。`kproof_c*` 通过是因为它们证的 VC 不依赖被改的 Ensure/lane（未逐条核对，是由"失败只在 both_manual"推断，不是独立验证）。

## 6. 重试与其他记录

- E3-22 变体 A 的 QCP 重新生成在高负载下用了约 13 分钟（原包 347 秒），一度疑似卡住，确认是慢而非死。
- 开发中多次因 Bash 工具对 `$()`、`for` 的限制把逻辑改为脚本文件；与结论无关。
- 进程清理：全部跑完后检查，无残留 coqc/qcp。
- E3-22 的 A、C、B 在 `nc/e322/all.sh` 里依次运行（保持总并发 32），OK 对照由 `nc/e322/after.sh` 排在其后；E3-33 的 A、B、OK 各自一次完成，没有重试。
- 复现命令（均在 `work/` 下）：`bash repro/b1/run.sh`（B1 20 例）、`bash repro/b1/false_post.sh`、`bash tools/scan_all.sh`、`bash tools/classify_all.sh`、`bash tools/callsites.sh`、`bash nc/e333/run.sh <OK|A|B>`、`bash nc/e322/run.sh <OK|A|B|C>`。
