# W17 报告：s8/u8 rminmax 全家（NEON u32-acc2 ↔ RVV u8v）

## 结论

**完成（含待监督者审核项）。** 五个 kernel（s8-rmin、s8-rminmax、u8-rmin、u8-rmax、u8-rminmax）各有一个 v2 包，位于 `pkgs/<k>/`。
每个包从空目录运行 `proof/check.py --jobs 32 --run-dir <空目录>`，rc=0，12 道门禁全部通过，VLEN 128/256/512 各检查一遍。

- **原版结论（主结果）：原版 RVV `*-rvv-u8v.c` 与 NEON 版不等价（XN-003 同族缺陷）。** 五个 kernel 全部有反例。反例需要 `rvv_ta_all_1s=true`（RVV 1.0 允许 tail-agnostic 把尾部写成全 1），并且 batch = k·VLMAX + r（0 < r < VLMAX）。
  对应门禁 `original_counterexample` 每次运行都重新编译、用 QEMU 重跑，要求：原版 B 在 ta_all_1s=true 下 A≠B，在 ta_all_1s=false 下 A=B，修复版（`_tu`）在两种设置下 A=B。
- **修复版结论（单独列出）：** 对 `_tu` 变体（V-006 风格：`__riscv_vmin/vmax(acc, vinput, vl)` 改为 `__riscv_v{min,max}[u]_vv_<t>m8_tu(acc, acc, vinput, vl)`），已经证明 NEON 原版 ≡ RVV 修复版，两个输出完全相等。这是 L1 候选，**需监督者审核**。`spec.c` 中没有新增条件，所以没有 `[VEKTO-C-候选]` 标记。
- 没有使用人工兼容改写（`manual-rewrites/` 不存在），QCP 没有 do-while 崩溃。R23（`input++`）和 R15（do-while 的 `--batch`）都由规则工具 1.10.0 完成。没有新规则请求。

## 最终命令、退出码、运行目录

命令（每个包各一次，不带 `--update`；`dev/go.sh` 先重新生成 ledger，再运行）：

`/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 pkgs/<k>/proof/check.py --jobs 32 --run-dir work/scratch/run/<k>-10`

| 包 | rc | 本地编译模块数 | 证明义务数（Print Assumptions） | 原版反例：ta=1 时 A≠B 的用例数 128/256/512（共 13504 例） | 日志 |
|---|---|---|---|---|---|
| s8-rmin | 0 | 123 | 279 | 1695 / 1352 / 854 | `logs/check-s8-rmin-10.log` |
| s8-rminmax | 0 | 155 | 350 | 2601 / 2109 / 1354 | `logs/check-s8-rminmax-10.log` |
| u8-rmin | 0 | 123 | 279 | 902 / 741 / 489 | `logs/check-u8-rmin-10.log` |
| u8-rmax | 0 | 123 | 279 | 3399 / 2661 / 1498 | `logs/check-u8-rmax-10.log` |
| u8-rminmax | 0 | 155 | 350 | 4163 / 3308 / 1952 | `logs/check-u8-rminmax-10.log` |

- 原版 B 在 ta_all_1s=false 下 A≠B 的用例数为 0；修复版在两种设置、三种 VLEN 下均为 0。NEON 对标量参考实现也是 0 不一致。
- 每个包的运行目录是 `scratch/run/<k>-10/`，里面有 `status.json`（各门禁、记录、调用闭包、axiom 清单、difftest 覆盖）。副本在 `logs/final-status-<k>.json`。汇总脚本：`python3 dev/summarize.py 10`。
- 开发期还有 `--update` 运行（`scratch/run/<k>-1`、`s8-rmin-3`）。它们用来生成存档的产物（`proof/lowered`、`proof/coq`、`proof/bridge`、`spec.c`、`spec/observation.v`、`proof/witness`），**不作为通过证据**。
- 反例的开发期原始日志：`logs/cex-<k>.log`（s8-rmin 无 json 摘要，其余四个有 `logs/cex-summary-<k>.json`）；门禁每次重跑，结果在 `status.json` 的 `original_counterexample`。

## 门禁（`lib/engine/check_engine.py`，五个包共用，包内 `proof/check.py` 只是入口）

1. identity：`impl/` 的 sha256 与 `ledger.json` 一致，并且与 `benchmark/XNNPACK`（867d5a34）中的原文件逐字节相同；`impl + variants/b_tu.patch = variants/*.tu.c`；共享库、规则工具的 sha256。
2. lowering：用 `tools-vendor/root/tools/rvv_ptr_lower`（v1.10.0，与仓库当前版本逐字节相同，sha256 `16d95282…`）重新生成 `proof/lowered/{neon,rvv-orig,rvv-tu}`，逐字节比较。
3. units：重新生成 `spec.c`（只含 `equivalent`，正则检查）、`bridge.c`、`observation.v`；kernel 单元与规则工具输出做 token 级一致检查；NEON 的 xnn_* wrapper 与 `impl/<t>-neon.h` token 一致；合同与 bridge 一致。
4. qcp_goals：QCP 重新符号执行，所有 goal 文件（bridge、NEON、RVV×3 个 VLEN、strategy）与存档逐字节相同。
5. proofs / compile / final_check：生成的证明脚本与存档相同；每个 Coq 模块从零编译；`Module Check : VC_Correct` 逐条实例化。
6. print_assumptions：每条义务的 `Print Assumptions` 只允许出现 `lib/assumptions-allowlist.txt` 中的公理。清单取自 W04，**没有新增**；实际出现 15 个，全部是 Coq 标准库的经典/外延公理，以及 QCP 的 C 模型参数（`sizeof_*`、`eval_addr_expr` 等）。
7. nonemptiness_witness：n=2 的具体实例，满足 `equivalent` 的 Require（statement 由 QCP 的 `equivalent_safety_wit_1` 自动生成，证明见 `proof/witness/NonEmpty.v`），只用到 4 个 `sizeof_*` 参数。
8. intrinsic_difftest：每个具名 Coq 函数对真实指令做差分（NEON：qemu-aarch64；RVV：qemu-riscv64，VLEN 128/256/512）。共 63 项检查，0 不一致。用例数：NEON vmaxq/vminq 各 4000，vpmax/vpmin 各 3000，vget_low/high 各 2000，vget_lane 1000，vld1q 600，vdupq 300（s8、u8 各一套）；RVV 每个 VLEN 下 vmax/vmin_tu、vle8、vmv_x_s 各 200，vredmax/vredmin 各 300，vsetvl 184（逐例证明满足 `vsetvl_rel`）。
9. call_closure：从 `equivalent` 出发，每个被调函数要么有经过证明的函数体（NEON kernel 与 xnn_* wrapper 在 `VekNeon<k>`，RVV kernel 在 `VekRvv128/256/512`，比较器在 `VekBridge<k>`），要么是共享合同库里声明的 intrinsic，且必须被 difftest 覆盖。唯一不由差分覆盖的是非指令的 `qcp_assert` 和规则工具产生的整寄存器拷贝 `qcp_p_copy_*`（在引擎里写明理由）。合同里不允许出现 `False`。
10. original_counterexample：见结论。

门禁自身的负面测试（`dev/neg.sh`，日志 `logs/neg-summary.log`）：篡改 `impl/`、`spec.c`、lowered 文件、证明脚本、QCP goal 文件，各自在对应门禁处失败（rc=1）。

## 修改清单（均在 `work/` 内）

- 规则工具输出：NEON 一侧 R23（`input++` → `input += 1;`）与 R15（do-while 的 `--batch` 移到循环体末尾），RVV 一侧指针形式改写；见各包 `proof/lowered/*/*.json`。没有手改源码，也没有自写改写脚本。
- 新增条件：无。
- 新增 shim：无 C 函数体。intrinsic 只有共享合同库：`lib/contracts/neon/{frontend.h,decls.h}`、`lib/contracts/rvv/{frontend.h.in,decls.h.in,Model.v.in}`（按 VLEN 实例化）和共享 Coq 模型 `lib/coq/{Vspec,NeonModel,NeonLanes,RvvLanes}.v`，sha256 记在每个包的 `ledger.json`。
- 证明：RVV kernel 证明由 `lib/engine/rvvbody*.py` 生成，NEON 由 `neonbody*.py` 生成（每条义务一个 `part_NNN.v`，`kernel_checked.v` 汇总）；bridge 由 `bridgebody.py` 生成。五个包共用一套生成器，按 (类型, 操作) 参数化。以 W04 的包为基础。

## 待监督者审核

1. **`_tu` 变体是 L1 候选：** 补丁是 `variants/b_tu.patch`，`ledger.json` 的 `program_variants.V-006-tu` 写明理由。它要求 `vd == vs2`（`qcp_p_v{min,max}[u]_vv_*_tu` 合同里有 `a0 == a1`），kernel 只以这种形式调用。
2. **RVV 合同里 tail 的存在量词：** `vle8`、`vredmax/min` 的 tail 位置用 `exists` 表示 RVV 1.0 tail-agnostic 的任意值，已定义位置是函数式的。`vsetvl` 用 `vsetvl_rel`（三段模型）。这是仅有的松散点。
3. **反例是 QEMU 证据，不是 Coq 定理：** 它依赖 QEMU 的 `rvv_ta_all_1s=true`，这是 RVV 1.0 允许的一种 tail-agnostic 实现。如果监督者希望原版结论也有形式化的版本（例如"原版 B 的合同在某个具体输入下不成立"），可以另外安排。
4. **环境前提：** 写在 `ledger.json` 的 `environment_premises`（RVV：frm=RNE，三段 vsetvl 模型，tail 任意；NEON：AArch64，FPCR.RMode=RN，FZ=0；本 kernel 是整数运算，浮点环境与结果无关）。
5. **观察关系：** 整数精确相等（`spec/observation.v`），不涉及浮点或 NaN。
6. 引擎、共享库的 sha256 写在 `ledger.json`。修改任何共享文件后需要重新运行 `python3 dev/mkledger.py`（`dev/go.sh` 会自动做）。

## 发现的问题和建议

- **同族缺陷：** 原版 RVV rmin/rmax/rminmax（s8、u8）都有尾部 agnostic 写入把累加器 lane 覆盖的缺陷。建议监督者把 XN-003 的记录扩展到这五个 kernel（上表有每个 VLEN 的反例计数），并在上游报告里说明最小反例：VLEN=128，batch=129，s8-rmin 输入全为 0、初值 0 时 A=0、B=-1（`logs/cex-s8-rmin.log` 第一条差异）。
- **`check_no_forbidden_text` 误报：** W04 的门禁正则会把 `From AUXLib Require Import ... Axioms` 里的库名 `Axioms` 当成禁用声明。我的版本（`lib/engine/gates.py`）先去掉 `Require` 语句再检查。其他 worker 如果也用 AUXLib 的 `Axioms`，需要同样处理，建议合并进共享门禁。
- **QCP：** 没有发现新的崩溃；`output[1]` 与 `output + sizeof` 都产生 `pointer_offset(output, sizeof(ST), ST)`，比较器要读 `*left` 并只能用 `left[1]`（已按此写 bridge）。

## 重试与失败记录

- 首次 `check.py` 运行因 `spec_sha256` 在 `spec.c` 存档前就计算而失败（`FileNotFoundError`），已修引擎；第二次因上面的 `Axioms` 误报失败，已修 `gates.py`；第三次通过。
- 开发期 s8-rmin NEON 的 `partial_solve_wit_13` 在整批诊断运行里失败过一次，单独重跑通过（原因未单独查明，疑为机器高负载下的资源/超时波动）；最终整包运行中该义务通过。
- 开发期的逐 witness 诊断任务（`logs/neon-*-wits.log`）因机器负载（约 400）很慢，其中 s8-rminmax 未跑完就被后面的整包运行取代；整包运行已覆盖全部义务。
- cex 运行中 QEMU 本身无重试（`qemu_retries` 为空）。
- 机器负载高（load ≈ 400+）使每个包的整体运行变慢，没有触发任何超时或 OOM。
