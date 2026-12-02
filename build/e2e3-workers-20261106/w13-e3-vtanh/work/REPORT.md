# W13 E3-01 f32-vtanh NEON ↔ FMA3 报告

## 结论

**未完成（环境阻塞）：`proof/check.py --jobs 32 --run-dir <空目录>` 的 rc=0 没有拿到。** 各组成部分都已在本机单独跑通并留有日志，阻塞只有一个：A（NEON）整核的 QCP 符号执行需要约 2.9 小时（最近一次 10439 s，rc=0），而本 worker 的后台调用在 2 小时（`timeout` 上限 7200000 ms）时被 harness 杀掉，杀掉时调用里起的所有进程（含 setsid 脱离的子进程，已实测）一起死。因此“一次调用里从空目录一口气跑完 check.py”在这个会话里做不到，需要监督者在没有 2 小时调用上限的环境里执行第 1 节的最终命令。

- 原版结论（L1，已在原版 kernel 上执行级复现）：**原版 A、B 不无条件等价**。A（NEON）的尾部 `xnn_load_tail_f32` 对剩余 1..3 个 float 整条读 4 个 float，越界最多 3 个 float；B（FMA3）用 maskload，不越界。`spec.c` 里保留这一事实，并把 `batch/4+3` 个可读 float 写成 `[VEKTO-C-候选]` 条件，A、B 在该条件下等价（证明按此条件）。
- 门禁里新增执行级复现（`check.py` 任务 `orig:oob`，`difftest/harness.c oob <n> <slack>`）：输入数组恰好 n 个 float、后面紧跟 PROT_NONE 页；FMA3（本机）对所有 n 通过，NEON（qemu-aarch64）在 n%4∈{1,2,3} 时 SIGSEGV（`qemu: uncaught target signal 11`），给 3 个 float 余量就通过。手工跑过 n=1,3,4,5,15,17，结果符合；已并入 check.py 的第 3 项最低要求。

## 1. 最终命令（需在无 2 小时调用上限的环境里跑）

```
cd /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w13-e3-vtanh/work
mkdir -p /abs/path/to/EMPTY_RUN_DIR   # 必须是空目录
/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir /abs/path/to/EMPTY_RUN_DIR
```

（check.py 自己会在 env-exec.sh 下重启；不带任何 `--dev-*`/`--update*` 开关；`status.json` 记录完整命令行。）预计耗时：A QCP 约 2.5–3 h（QCP 阶段只占 1 个 CPU，期间 B、E、差分、库、见证等并行），之后 A 的 407 个自动引理 + 13 个手证模块约 1 h；总 4–4.5 h。限额：QCP A 的 `timeout` 为 14400 s（> 7200 s 的理由：整核符号执行，16 宽主循环 4 组 × 约 28 个 wrapper 调用占绝大部分，W05 同单元 7200 s 超时、W13 第一次 13500 s 才完成，见第 6 节）。

门禁（全部在 check.py 里）：identity（源文件/树的 sha256）、lowering 与重新生成的 QCP 输出比对、QCP goal 与 lowered 一致、bridge 合同与被证 kernel 合同逐字相等、B1 扫描、全量 `Print Assumptions`（白名单 `proof/assumptions-allowlist.txt`）、intrinsic 差分（真重跑并重新生成 Coq 数据）、调用闭包、非空性见证、原版不等价的执行级复现。

## 2. 来源与身份

| | 路径（impl/ 下） | sha256 |
|---|---|---|
| A (NEON) | `src/f32-vtanh/gen/f32-vtanh-neon-rational-9-8-div.c` | `a9ebe7ed40af816c02d800836055ee16430a630bfcc5a71c6c87514929a95191` |
| B (FMA3) | `src/f32-vtanh/gen/f32-vtanh-fma3-rational-9-8-div.c` | `0570ae39af68c4a1b336aa8a9368907c19b1bda1c7aec1b23853e74d52bf4d0a` |

XNNPACK `867d5a34`，与 `benchmark/XNNPACK` 字节相同；未对原版做任何手改。规则工具用包内 `tools-vendor/rvv_ptr_lower`（v1.13.0，sha256 `6c617159…`，与仓库当前版本一致）。NEON 单元按监督者 11-08 的方式生成：`--isa neon --preprocessed --config tools/rvv_ptr_lower/config-neon-xc.json`，该配置 sha256 `df022550…`（任务书里写的是 `5b066e6f…`，实际仓库文件是 `df022550…`，ledger 记录的是实际文件）。没有人工兼容改写（`manual-rewrites/` 不存在），QCP 没有在 do-while 附近崩溃。

## 3. 规格与条件

- `spec.c`：`equivalent` 的输入域、`outputs_related`、调用过程；`[VEKTO-C-018]`：input/output 不重叠，**不覆盖原地调用**（input == output 的调用不在证明范围内）；`[VEKTO-C-候选]`：`batch/4+3` 个可读 float（A 的尾部读越界，见上）。`Require` 里 `(batch>>2)==batch/4` 与 `batch%4==0` 重复，冗余但无害，保留。
- 观察关系：数值相等或两边都是 NaN（`spec/observation.v`）。P-NaN：A、B 在全部 2^32 个输入上逐比特一致（第 5 节），lane 桥 `tanh_lane_bridge : forall x, obs (neon_tanh_lane x) (x86_tanh_lane x)` 已证，故不需要 NaN 条件或 `variants/` 条目。
- 环境前提（ledger 里）：NEON `FPCR.RMode=RN`、`FZ=0`、AArch64；x86 MXCSR=RNE、DAZ/FTZ 关。

## 4. 证明产物与本轮（11-09）新增/修复

A（NEON，X-C，ns `E3Unit`）：整核 QCP 427 个 VC，其中 407 个由 `vc_auto_x`（见下）自动证，13 个手证（`proof/coq/Unit/vtanh_{head,wrap,kernel}.v`）。B（FMA3，ns `TanhFma3U`）：594 个 VC，`genvc_b.py --chunk 1`（一个引理一个文件，约 594 个文件；546 个自动见证）。`equivalent`（ns `E3Equiv`）：8 个 VC，手证 `equivalent_proof.v`。

本轮发现并修复的问题（都改在证明材料里，不改规格、不加公理）：

1. **`sep_apply` 的 `unify_prewithgoal` 预处理是手证的性能瓶颈**。QCP 的 `sep_apply` 先对“引理每个原子 × 目标每个原子”做 `unify`，目标有 ~100 个单元时，输出侧引理（31 个原子）一步 >1 小时。引理已全部实例化时这一步只是白做；`proof/coq/Unit/vtanh_head.v` 里新增 `fsep_apply`（逐字拷贝 QCP `sep_apply`，只去掉 `unify_prewithgoal`），手证里全部改用它。`mk_k_entail_wit_2` 从 >3600 s（未完成）降到 2243 s，其余手证模块 15–1800 s。最小对照见 `dev/coq/Unit/mt_e22.v`（单原子逐步计时：lift 0.9 s、assoc 9 s、rewrite 0.7 s；`unify_prewithgoal` 单步 >4 min）。
2. **手证标签与当前 QCP goal 不对应**（之前对旧 goal 编译通过，从未对最终 lowered goal 重新编译）：`return_wit_1` 与 `return_wit_3`（batch=4 与 12）对调；`entail_wit_4_1`（batch<64 的 4 宽回边）与 `4_2`（batch≥64）对调，且 4_1 还需要对 `c0<8` 再分一次情形（`destruct (Z_lt_ge_dec c0 8)`）。已按当前 goal 修正，13 个手证模块对 `proof/lowered/neon/qcp/unit_qin_goal.v` 全部重新编译通过（rc=0）。
3. **`vc_auto` 对 16 宽循环体的 3 个 VC（partial_solve_wit_143/144/147）要 6600–7200+ s**（两个 6609/6659 s 通过，第三个超过 7140 s 被杀），不满足 7200 s 单文件限额。原因：这些 VC 的单元值是上百节点的表达式树（整条有理 tanh），`entailer!` 逐对 unify。新增 `vc_abs`/`vc_auto_x`（`proof/coq/AvxShim/AvxAuto.v`）：先把每个单元的值 `set … in *` 再 `clearbody` 成不透明变量（两侧同一变量），失败则退回原 `vc_auto`。这是对目标的泛化，通过检查的证明仍是原 VC 的证明；对 143/144/147 降到 851/873/851 s，对其它慢引理 2–5 倍（`c2_l2` 1257→295 s，`c6_l2` 1606→434 s，`c2_l4` 590→120 s）。`gen_proof_a.py` 改为生成 `vc_auto_x`。
4. **原版不等价的执行级复现**（上节），之前只有模型层面的结论。

## 5. 差分结果

- **整核差分**（`difftest/`）：batch 1..70 个元素及 120..8192 等长度，输入贴保护页，输出贴保护页并带哨兵，两侧输出逐位相同；穷举 `exh`/`exhmix`：全部 2^32 个输入（`exhmix` 每个值都走过尾部路径），A、B 4096 块哈希（含 NaN 载荷）完全相同；`bash difftest/run_exh.sh`，42 s。这是差分证据，不是证明。
- **lane 函数对真指令的差分（Coq 数据 + vm_compute）**：NEON MIN/MAX/MUL/DIV 各 21024 例、FMA 52768 例、GLOW/GHIGH/SEL/DUP 各 20000 例（qemu-aarch64）；x86 MIN/MAX/MUL/DIV 各 21024 例、FMA 52768 例（本机 gcc）；总计 neon_lanes 216864 例；**0 不一致**。容差（只影响 NaN 载荷，不影响 `obs`）：NEON FMA 与 x86 MUL/FMA 在“两个乘数都是 NaN”时只比较到“都是 NaN”（编译器可交换可交换运算的操作数）；`dev/mulmis.py`、`dev/fmamis.py`、`dev/fmacheck.py` 逐条核对了全部偏差 lane（412 条 x86 MUL 记录、2008 个 NEON FMA lane）：0 条无法解释，其余 NaN 来源（默认 NaN `0xFFC00000`/`0x7FC00000`）逐位核对。
- **x86 list 级（`avx_*_list` 合同函数）**：`contracts/x86/difftest/{gen_pool.py,avx_dt.c,gen_coq.py}`，117607 例，`DiffData.v`+`DiffCheck.v` 在门禁里真重跑重生成；**披露：`mul_list` 首次 DiffCheck 失败**（两个操作数都是 NaN 时载荷偏差，与 lane 级相同的编译器操作数交换），改为 NaN 容差 `leqb_nan`（与 lane 级一致），重跑 rc=0。
- 差分是忠实性证据，不是证明；faithfulness 记录数量与 sha256 在 `ledger.json` 的 `difftest` 里，check.py 与重新产生的结果比对。

## 6. QCP 运行记录

| 单元 | 次数 | 结果 |
|---|---|---|
| A（NEON X-C，整核） | 1 | 13500 s，rc=0，427 VC（`unused_params` 修复前，已作废） |
| A（`store_tail` 注释修正后） | 2 | 7399 s，rc=0，427 VC |
| A（加入 `unused_params == unused_params@pre`，**最终**，`dev/unitAx3`） | 3 | **10439 s，rc=0**，427 VC、444 个 Definition |
| B（FMA3） | — | 约 5 min，594 VC |
| E（`equivalent`） | — | 数十秒，8 VC |

A 的 QCP 超过 7200 s 的理由：整核符号执行，16 宽主循环（4 组 × 约 28 个 wrapper 调用）占绝大部分；切段探针只留 4 宽循环 108 s、只留尾部 115 s，整核 13500/7399/10439 s（负载均值 300–1300 的共享机器上，波动很大）。`QCP_TIMEOUT['neon']=14400`，prlimit 96 GiB。

**B1（按值结构体 + `where` 的缺陷，监督者 11-08）扫描：** 命令 `python3 build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py <goal.v>`（脚本放在 `proof/lib/scan_goal.py`，check.py 对 A、B、E 三个 goal 都实际执行并要求 0 个重复地址 VC）。结果：A `427 VCs, 27052 LHS atoms examined, 0 VCs with duplicate-address LHS`（`logs/scan_unitAx3.txt`）；B 594 VC / 829 原子 / 0；E 8 VC / 20 原子 / 0。写堆的被调函数全部是指针形参（规则工具 X-C），没有按值结构体 + `where`。

## 7. 本轮实际验证了什么、没验证什么

已在本机单独验证（日志在 `logs/`）：

- 13 个 A 手证模块对最终 lowered goal：全部 rc=0（`logs/r3_mk_*.log`，`logs/mt2_e23.log`）。
- A 的 407 个自动引理（`vc_auto_x`，对最终 lowered goal 生成的 `kproof_c*.v`，每个 `timeout 7200`、32 GiB）：`dev/run5.sh`，汇总 `logs/k5.summary`、逐文件日志 `logs/k5/`。**截至本报告：184 个 rc=0，0 个失败**（中位 223 s，最长 4933 s，均在 7200 s 以内）；其余约 223 个在 2 小时调用上限处被截断，没有失败记录，**未验证**。`dev/run5.sh` 已改成可续跑（跳过已有 `.vo` 的文件），续跑命令：`env-exec.sh bash dev/run5.sh`（在 `dev/coq/Unit` 里编译，库已就绪）。机器负载均值 270–360 的共享环境下，最重的几个 16 宽循环 VC 用时 4000–4900 s，离 7200 s 有余量但不大。
- B（FMA3）、`equivalent`、差分、DiffCheck、见证、oob：`dev/smoke2.sh`（`--dev-skip-neon`，B/E 的 QCP 从头跑，不用 `--dev-reuse-qcp`，我自己加了 `timeout 7000`）。结果：B 的 QCP、B 的 137 个 chunk 中 **136 个编译通过**、E（8 个 VC）通过、x86 list 级 `DiffData`/`DiffCheck` 在门禁里重新生成并编译通过、NEON/x86 lane 差分 Coq 检查通过、FMA3 与 bridge 见证编译通过、oob 门禁的 52 个用例符合预期（NEON 在 n=1,2,3,5,6,7,9,15,17,33,65 且无余量时 SIGSEGV，n=4,8 与余量 3 时存活；FMA3 全部存活）。**最后一个 chunk `c082`（`partial_solve_wit_63..66`，B 的 16 宽循环）跑到 7000 s 总限额被我自己的 `timeout` 终止（它从 07:31 起已跑 6800+ s），所以这次 smoke 没有走到 B 的 Final.v、B1 扫描、Print Assumptions 门禁等后续步骤**。结论：B 的 16 宽循环 VC 一次 4 个一个文件太重，已把 `genvc_b.py` 的 `--chunk` 改成 1（一个文件一个引理，约 594 个文件，ledger 已重算）；一个引理的耗时我没有单独量过，上限估计 1500–2500 s（旧数据：12 个一组最长 6498 s），**此处是未验证的风险**，建议监督者在最终运行里留意 `coqc-unitB-c*` 的最长耗时；如果仍超 7200 s，需要为 B 做类似 A 的 `vc_abs`（B 的单元是 `UIntArray.full … (avx_*_list …)`，模式不同）。这一次不是“通过”的运行（A 被跳过且被终止，没有 status.json）。
- A 的 QCP 前端：`dev/unitAx3`（10439 s，rc=0）；`proof/lowered/neon/qcp` 与它逐字节相同。

**没有验证（受 2 小时调用上限阻塞）：** A 前端在 check.py 里的完整执行（QCP 重新生成 + 与 lowered 比对）、`Final.v` 的 Print Assumptions 在 unitA 上的解析（unitB、unitE 的解析路径在 smoke 里走到）、调用闭包与 contracts_match 在 A 上的执行。这些代码路径在 smoke 里用 `--dev-reuse-qcp neon` 之外没有办法覆盖，A 的 QCP 阶段不跑就没有 `unitA` 的 goal；已通读代码，仍需要一次完整运行确认。

## 8. 修改清单（均在 work/ 内）

- 规则工具输出：只有 `proof/lowered/`（由 vendored v1.13.0 生成，check.py 重新生成并逐字节比对）。无新规则、无手改源码。
- 新增条件：`[VEKTO-C-018]`（不重叠，不覆盖原地调用）、`[VEKTO-C-候选]`（`batch/4+3` 可读 float，依据：XNNPACK 对 NEON 声明 `XNN_OOB_READS`，且上面的执行级复现）。
- 新增 shim：无新增（共享 NEON/x86 合同库不变；`trivial_forwarding_wrappers` 为空）。
- 本轮 Coq 变更：`vtanh_head.v`（`fsep_apply`）、`vtanh_kernel.v`（标签修正、`4_1` 的情形分析）、`AvxAuto.v`（`vc_abs`/`vc_auto_x`）、`gen_proof_a.py`；`check.py`（B 的 chunk 12→1、`orig:oob` 门禁、`Require` 依赖正则修正——旧正则不识别带点的模块名，导致 Final.v 早于 `flat_goal` 编译）；`difftest/harness.c`（新增 `oob` 模式）；`contracts/x86/difftest/gen_coq.py`（`mul_list` NaN 容差）。
- 建议（供监督者）：NEON 与 x86 的共享合同库可以合并成一个跨 kernel 的库；`fsep_apply` 与 `vc_abs` 对其它 NEON/x86 整核证明（大量单元的 VC）同样适用，可以放进共享证明库。

## 9. 发现的问题与下一步

1. **harness 限制（阻塞）：** 后台调用上限 2 小时，调用结束时（含超时）其下所有进程（含 `setsid nohup` 脱离的子进程）被杀。复现：`dev/survive_test.sh` 以 `timeout: 60000` 起一个脱离的 `sleep 240; touch` 子进程，调用在 60 s 被杀，子进程没有留下标记文件。A 的 QCP 需 2.5–3 h，所以无法在一次调用里完成。建议监督者在没有此限制的环境执行第 1 节命令，或批准把 A 的 QCP 阶段在 check.py 里做成可断点续跑（目前没有这个功能，也不会在正式运行里加 `--dev-reuse-qcp`）。
2. **QCP 缺陷线索：** `sep_apply` 的 `unify_prewithgoal` 在大目标上二次/更糟的代价（上面第 4 节 1）；`vc_auto` 的 `entailer!` 对大表达式树单元的 unify 开销（第 4 节 3）。
3. 当前后台调用默认 10 分钟上限（`run_in_background` 不带 `timeout` 时，实测 600 s 被杀），不带 `timeout` 的长任务会被静默杀掉；本轮前期有若干实验因此丢失（`relaunch1.sh`、`runmt_e.sh` 等），已用显式 `timeout` 重跑，结论只采用完整跑完的数据。
4. 重试记录：A 手证模块对旧 goal 编译通过、对最终 lowered goal 失败（标签对调），本轮才发现并修复；B 的 chunk 12 个 VC 一个文件最长 6498 s，先改为 4 个一个文件，仍有 `c082` 在 6800 s 后未完成，最终改为 1 个一个文件。

## 10. 残留进程

结束前用 `pkill -f` 清理；harness 的 PID 命名空间每次调用独立，调用结束时其下进程随之结束。没有已知残留的 coqc/qcp。
