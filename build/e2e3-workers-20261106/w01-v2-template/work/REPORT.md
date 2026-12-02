# W01 报告：f32-vadd v2 模板包

## 结论

**完成（有一项已声明的缺口）。** `work/f32-vadd-v2/` 从空运行目录执行 `proof/check.py --jobs 32` 得到 rc=0，88 个模块全部重新编译，身份、重生成比对、调用闭包、FinalCheck、Print Assumptions（560 个证明义务）、非空性见证全部通过；两个负向对照（加入 Axiom、Require 不可满足）都被拒绝。
**缺口：** 只覆盖 RVV VLEN=128、`e32m8`，VLEN 256/512 没有检查，不满足规则 5。已写入 `ledger.json` 的 limits 和 `README.zh-CN.md`。

## 最终命令与证据

- 最终运行：`python3 work/f32-vadd-v2/proof/check.py --jobs 32 --run-dir work/logs/run9`，由 `logs/start_run.sh run9` 启动，run9 目录事先不存在。
- 退出码：rc=0（`logs/run9.out` 末行）。`logs/run9/status.json`：`passed: true`，`freshly_compiled_local_modules: 88`，`parallel_jobs: 32`，八项 gates 均为 true，`reused_experiment_vo_files: false`。
- run9 是在最后一次修改包内文件（`ledger.json`、`README.zh-CN.md`、`check.py` 里的 `not_regenerated_goal_files`）之后启动的，所以它对应最终包内容。
- run7、run8 也是通过的（rc=0，88 模块）。它们与 run9 在时间上有重叠：run7 是上一轮上下文中断后，我误以为已死而重新启动 run8 时发现它仍在跑，run8 又被我用 `pkill` 终止未果，三者并发运行，各用各的运行目录，互不影响。run7、run8 对应的包在 `ledger.json`/README/`status.json` 备注上略早于 run9，只有 run9 作最终证据。
- 关键日志：`logs/run9/status.json`、`logs/run9/FinalCheck.log`、`logs/run9/jobs/FinalCheck/pa_*.out`（560 个 Print Assumptions 输出）、`logs/run9/Witness.v`、`logs/run9/Witness.log`。
- 负向对照（都在包的临时副本中运行）：

| 对照 | 做法 | 结果 | 日志 |
|---|---|---|---|
| a | 在 `proof/bridge/QcpVadd/VaddBits.v` 末尾加 `Axiom bogus_axiom : False.` | rc=1，被文本门禁拒绝（`Forbidden declaration in ...VaddBits.v`） | `logs/neg-a1/check.out` |
| a2 | 在副本里关掉文本门禁（`FORBIDDEN` 改成永不匹配），在 `bridge_checked.v` 里加 `Axiom bogus_false : False.` 并用它证明 `proof_of_preserve_float_return_wit_1`，检验 Print Assumptions 单独能否拦住 | rc=1，`Axioms outside the allowlist: bogus_false`（在 `check_assumptions` 处失败，所有模块已编译通过） | `logs/neg-a2-2/check.out` |
| b | `spec.c` 的 Require 加 `&& n < 0`（`--update-lowered` 重新生成 lowered，使 QCP 证明仍然成立） | rc=1，非空性见证门禁拒绝：`Witness.v` 中见证证明无法与新语句统一（`(1 ?= 0) = Lt`）。此前所有门禁（包括 FinalCheck 与 Print Assumptions）均通过，即证明了 Require 不可满足时旧门禁会空证通过，新门禁才能拦住 | `logs/neg-b-1/check.out` |

  a2 先用 `Hypothesis` 试过（`logs/neg-a2-1`）：Coq 在本配置下把 `Hypothesis` 在 Section 外视为错误，编译阶段就失败，没有测到 Print Assumptions，所以改用 `Axiom`（重试，见下）。

## v1 → v2 文件映射

v1 = `build/qcp-kernel-framework/verification/qcp/verified/f32-vadd/`（只读）。内容未改，只移动并补充。

| v1 | v2 | 说明 |
|---|---|---|
| `impl/testNEON.c`、`impl/testRVV.c` | `impl/` 同名 | 逐字节相同，sha256 `f7f8f8ff…33eeb5`、`6497d442…2cee593`，记在 `ledger.json::sources` |
| `spec.c` | `spec.c` | 只保留 `equivalent`；观察关系抽到 `spec/observation.v` |
| （内嵌于 `spec.c`/`proof` 中的观察定义） | `spec/observation.v`、`spec/observation.h` | `same_value`、`outputs_related` |
| `contracts/VaddComparator`、`contracts/VaddWrapper`、`proof/c/*` 中的合同 | `proof/bridge/bridge.c`、`proof/c/*/*.strategies`、`proof/bridge/undef_full_def.h` | 两侧合同、`compare_outputs` 合同 |
| `proof/coq/*`（桥接与检查模块） | `proof/bridge/{QcpVadd,NanBridge,VaddComparator,VaddWrapper}/*.v`（桥接）与 `proof/coq/*`（by-value/循环/RVV 证明） | `VaddWrapper/WrapperLogic.v` 从 `proof/coq/` 移到 `proof/bridge/` |
| QCP 生成的 `*_goal.v` | `proof/lowered/*` | 重新生成，与旧目标只在 import 行不同 |
| `proof/check.py`、`prepare.py`、`coverage.py`、`parallel.py` | `proof/check.py`、`proof/lib/{prepare,coverage,parallel,gates}.py` | `gates.py` 是新增的门禁实现 |
| `proof/manifest.json` | `proof/manifest.json` | 路径改为 v2 布局 |
| `proof/status.json`、`review-status.json`、`negative-status.json`、`layout-audit.json`、`source-audit.json`、`native-status.json` | （不带） | 历史结果不作证据；状态只由 `<run-dir>/status.json` 产生 |
| `proof/native.py` | **未移植** | v1 的有限原生回归没有搬过来，本包只含证明门禁 |
| `proof/automation/*` | （不带） | 不属于 v2 门禁 |
| `shared/c-shim/{f32,runtime}` | `shim/{f32,runtime}` | 逐字节复制，树哈希 `502c05554e…812f0`（`runtime` 当前没有被门禁使用） |
| — | `proof/assumptions-allowlist.txt`、`proof/witness/NonEmpty.v`、`ledger.json`、`README.zh-CN.md` | 新增 |

## 新门禁的实现

均在 `proof/lib/gates.py`，由 `proof/check.py` 依次调用。

1. **调用闭包**（`coverage.py`）：从 `equivalent` 出发展开所有被调函数，每个都必须在 manifest 里有对应的已编译证明，闭包写入 `status.json::call_closure`（27 个函数，含 `test_neon`、`test_rvv`、`compare_outputs`、各 intrinsic shim）。
2. **FinalCheck**：对每个根 `VC_Correct` 模块类型生成 `Module Check_<ns>_<stem> : <ns>.<goal>.VC_Correct := root.instance`，保证每条证明义务都由编译出来的证明实例化。同时文本门禁禁止 `Admitted|admit|Axiom|Parameter|Conjecture|Hypothesis|Variable(s)`、`Declare Module`、`Unset Universe Checking`（QCP 生成的 `*_goal.v` 自己在 Module Type 内声明 `Axiom proof_of_*`，所以只豁免它们）。
3. **Print Assumptions**：对每个 `VC_Correct`（含 Include 的策略类型）的每个字段，在 `FinalCheck.v` 里执行 `Redirect "pa_N" Print Assumptions Check_….field.`，共 560 个义务。`check_assumptions` 解析输出（"Closed under the global context" 或 `Axioms:` 块），未列入白名单的名字立即失败；还拒绝 `Section Variables`、`Opaque` 等意外类型。Coq 的 `Print Assumptions` 会穿过封印的 `Check_*` 模块，所以证明里藏的公理会被看到（对照 a2 已验证）。
4. **非空性见证**：`translate_require` 把 `spec.c::equivalent` 的 `Require` 确定性翻译成 Coq 命题 `equivalent_pre_satisfiable : exists (n_pre … : Z) (A B : list fp32) (s : model), pure /\ (spatial) s`。翻译后的纯部分和空间部分，与 QCP 为 `equivalent_safety_wit_1` 生成的前提逐项比对（去掉空白与括号后相等），防止翻译器与 QCP 理解不一致。`proof/witness/NonEmpty.v` 给出具体实例（n=1，input_a=4，input_b=20，left=36，right=40，输入内存为 +0.0f，输出未初始化）并证明 `equivalent_pre_nonempty`；`Witness.v` = 生成语句 + 证明 + `Print Assumptions witness_check`，并同样检查白名单（Coq 在 Witness.v 里按最短名字打印，所以做后缀匹配）。文法限制：`&&` 连接的整数比较，加一个 `*` 连接的 `FloatArray::full/undef_full` 序列，超出会 assert 失败而不是悄悄通过。

## 白名单（`proof/assumptions-allowlist.txt`，15 条）

由第一次完整运行经验得出：560 个义务中 547 个提到公理，13 个是闭合的。括号内是出现的义务数。

Coq 标准库（经典/外延性原理，来自 Flocq/Reals 与 QCP 自动化）：
- `Classical_Prop.classic`（363）：排中律
- `ClassicalDedekindReals.sig_not_dec`（363）、`sig_forall_dec`（363）：Reals 中 Dedekind 实数的经典可判定性
- `FunctionalExtensionality.functional_extensionality_dep`（494）：函数外延性，内存模型引理使用
- `PropExtensionality.propositional_extensionality`（63）：命题外延性

QCP 2.1.4 的 C 语义参数/公理（`Rocq/SeparationLogic/CNotation.v`）：**这是可信基的一部分，本包没有证明它们**：
- `CNotation.sizeof_struct_type`、`sizeof_union_type`、`sizeof_enum_type`、`sizeof_alias_type`（各 355）：命名类型大小的环境参数
- `CNotation.eval_addr_expr`（478）：地址表达式求值
- `CNotation.eval_addr_expr_congr`、`LE_arrow_field_congr`、`RE_addr_of_congr`（各 40）：求值/字段访问/取地址对表达式等价的同余
- `SeparationLogic.Snaive_C_Rules64.eval_addr`（40）：64 位规则集里的取址公理
- `CNotation.addr_of_LE_var_not_zero`（1）：局部变量地址非空（环境前提，用于 `&params` 的 NULL 检查）

没有 `Admitted`，也没有包内自定义的公理。

## 修改清单

- 规则工具输出：本包不需要 RVV 指针改写（继承 v1 已改写好的 shim 版证明），`impl/` 没有被改写，也没有写任何临时改写脚本。
- 新增条件：无（`ledger.json::conditions` 为空）。没有出现反例。
- 新增 shim：无。`shim/` 与 v1 共享 shim 逐字节相同。
- 为 v2 结构做的改动：`undef_full` 的 `Extern` 声明从 `wrapper.strategies` 抽到 `proof/bridge/undef_full_def.h`（StrategyCheck 看不到 `.strategies` 内联的 Extern）；`bridge.c` 添加对 `VaddWrapper.WrapperLogic` 的导入；`WrapperLogic.v` 迁到 `proof/bridge/VaddWrapper/`；`parallel.py` 的模块路径改为 `run/coq/<ns>/<name>`；`manifest.json` 路径更新。
- 门禁新增：`gates.py`、`assumptions-allowlist.txt`、`proof/witness/NonEmpty.v`。

## 重试与失败记录

| 运行 | 失败原因 | 处理 |
|---|---|---|
| run1、run2 | `prepare.review_units` 断言失败：spec.c 的头部注释块被当作 preamble 指令，在 bridge 的 preamble 中找不到（`spec.c preamble directives absent from the bridge preamble`） | 修正 spec.c 头部注释与 `prepare.preamble_lines` 的处理，使注释不参与指令比对；run2 仍是同一错误，修正在 run3 之前完成（具体 diff 由迁移脚本与 `prepare.py` 当前内容为准，未单独记录） |
| run3 | `.strategies` 里内联的 `Extern Coq (FloatArray::undef_full ...)` StrategyCheck 看不到 | 抽到 `proof/bridge/undef_full_def.h` |
| run4 | coqdep 路径错误（`parallel.py` 仍用旧目录） | `parallel.py` 改成 `run/'coq'/(ns or 'relations')/name` |
| run5 | `bridge.c` 缺少 `VaddWrapper.WrapperLogic` 导入 | 加 `Import Coq Require Import VaddWrapper.WrapperLogic`，把文件迁到 `proof/bridge/VaddWrapper/` |
| run6 | `Print Assumptions` 输出文件名 `pa_N` 与 `pa_N.out` 不一致；空间部分解析漏掉 `**  (FloatArray` 前缀；Witness.log 中公理名为非限定名 | 改 `gates.py`（读取 `.out`、`lstrip('*')`、后缀匹配）；run6 用 `--update-lowered` 重生成 lowered |
| run7/run8/run9 | 均通过；见上 | run9 为最终证据 |
| 对照 a2 的第一次（`neg-a2-1`） | `Hypothesis` 被 Coq 当错误，未测到目标门禁 | 改用 `Axiom`（`neg-a2-2`） |

另外：见证证明的开发中有若干 Coq 错误（范围参数化、`**` 左结合、`mod` 的 `lia` 失败等），都在 scratch 里解决。

## 迁移到其他 kernel

- 可原样复用：`proof/check.py`、`proof/lib/`、白名单、`shim/f32`。
- 需要替换：`impl/`、`spec.c`、`spec/observation.v`、`proof/bridge`、`proof/coq`、`proof/c`、`proof/annotations`、`proof/manifest.json`，lowered 通过 `--update-lowered` 重新生成并人工审 diff。
- 见证门禁依赖 `translate_require` 的文法（整数比较 + `FloatArray` 数组）；换数据类型要扩文法，并重写 `NonEmpty.v`。
- `ledger.json`、白名单、`UNITS`（`coverage.py`）里的调用闭包根需要换；白名单要在新 kernel 的首次完整运行里重新核对，不能直接继承。
- 修一个 spec 的小改动不需要重写证明的前提：只在 `spec.c` 的 Require/Ensure 局部变化时，才可能只重做 wrapper 单元；其他需要实测，没有验证过。

## VLEN 缺口

本包仍是 v1 的配置：RVV VLEN=128，`e32m8`（32 lane），vsetvl 为 RVV 1.0 shim，尾部为任意值。规则 5 要求在 VLEN 512、128、256 下检查，**256 和 512 未做**。如需补齐，需要把 `shim/f32` 与 `proof/coq/QcpRvv32`/`ByvalueRvv` 中的 lane 数参数化，再按 VLEN 复跑；这超出 W01（模板迁移）的范围，建议另立任务。

## 发现的问题与下一步

- **QCP/Coq 行为：** Coq 8.20 在本 flags 下把 Section 外的 `Hypothesis`/`Variable` 当错误，所以文本门禁之外它们自己也被拦住，但 `Axiom` 不受影响，因此 Print Assumptions 门禁是必要的（a2 已证明有效）。
- **空证风险：** control b 证明了 QCP 在 Require 不可满足时仍然 rc=0，只有非空性见证能发现；以后所有包都应带此门禁。
- **遗留目标文件：** `QcpNeonLoop/neon_loop_unit_goal.v` 与 `QcpRvv32/rvv_loop_unit_goal.v` 是沿用的旧目标文件，没有被 QCP 重新生成，也没有漂移检查，只作为定义使用；证明义务的陈述来自重新生成的目标。已在 `status.json::not_regenerated_goal_files` 和 README 里说明。建议监督者审核这一点，下一版应该改成可重新生成。
- **`native.py` 未移植：** v1 的有限原生回归（跑 shim 运行时）没有搬过来，`shim/runtime` 目前没被使用。是否需要由监督者决定。
- **规则 6 说明：** 本 kernel 的观察关系是“数值相等或两边都是 NaN”（默认），没有 NaN 转整数/copysign/比特比较的场景，不需要按 ISA 的 NaN 规则另写语义。
- **环境并发：** run7/run8/run9 并发运行，没有出现 OOM。
