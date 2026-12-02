# W10 报告：E2 f32-vsigmoid（x86 AVX `rr2_p5_div_u16` vs RVV `rr2_p5_div_u2v`）——审计修复轮（v3）

## 结论

**完成（审计修复轮，含"包可搬动"的第二次修复；最终证据见下一节 `pkgmove-move5`，rc=0）。** 新包 `f32-vsigmoid-v3` 在空运行目录 `runs/v3final2` 下（第二次修复之前）从头运行 `proof/check.py --run-dir … --jobs 32`，rc=0（327 项 PASS，0 项 FAIL）。本轮只修监督者 2026-11-09 审计列出的问题（合同比较、差分测试重跑、规则工具入包并钉死、status.json、B1 扫描）。**规格、输入域、观察关系、条件都没有变**；仍然没有新增条件，没有反例。旧包 `f32-vsigmoid-v2` 和 `runs/final` 原样保留，没有改动，也不再作为证据。

## 第二次修复（2026-11-09 12:40Z 监督者复检：包不自包含）——最终证据

**完成。** 把包复制到 `work/pkgmove-move5/`（该目录里只有 `f32-vsigmoid-v3/`，没有同级的 `target-gen`），在那里从空运行目录运行 `check.py --run-dir …/pkgmove-move5/run --jobs 32`，rc=0（339 项 PASS，0 项 FAIL）。这是本轮的最终证据；前面的 `runs/v3final2` 是修改之前的运行，不再作为最终证据（它仍然说明规格与证明本身通过）。

- 命令：`bash scratch/rcmove.sh move5`。脚本先 `unset VEKTO_TOOL_DIR`，把 `work/f32-vsigmoid-v3` 复制到空的 `pkgmove-move5/`，再以 `pkgmove-move5` 为当前目录运行 `timeout 20000 python3 -u pkgmove-move5/f32-vsigmoid-v3/proof/check.py --run-dir pkgmove-move5/run --jobs 32`。没有 `--update*`。日志 `logs/move5.log`（末尾 `RESULT: PASS`、`EXIT rc=0`）。`pkgmove-move5/run/status.json` 记录完整命令行、`rc=0`、`jobs=32`、`failed_gates=[]`、四个阶段全部完成、`VEKTO_TOOL_DIR_set=false`、`qemu_crash_retries=[]`、墙钟 5703 s、`check_py_sha256=ab544144…5b02`。
- `diff -r -q -x __pycache__ f32-vsigmoid-v3 pkgmove-move5/f32-vsigmoid-v3` 无差异，所以被运行的就是当前交付的包。
- x86 QCP：CPU 1320 s，墙钟 1321 s；五个阶段的 QCP goal sha256 与此前相同（goal sha 门禁全部 PASS，6 条）。
- B1 扫描：`python3 …/w18-qcp-byvalue-audit/work/tools/scan_goal.py pkgmove-move5/run`（输出 `logs/move5-b1scan.log`）：`TOTAL: 3004 VCs, 11786 LHS atoms examined, 0 VCs with duplicate-address LHS in 18 files`。
- 没有残留的 coqc/qcp/check.py 进程。

### 本次修改（只针对"包不自包含"，外加两处为了能跑完而做的基础设施修复）

1. **target-gen 入包（监督者要求的修复）。** 把 `work/target-gen/` 复制为 `f32-vsigmoid-v3/target-gen/`，证据文件 `diff-try1.out`、`mutant/mut.c`、`mutant/out.txt` 放在 `target-gen/evidence/`（20 MB 的 mutant 运行目录没有入包）。`ledger.json` 里 `frozen_copy`、证据 log、script、negative_control 全部改为相对包根的路径；新增 `target_generation.files`，固定 10 个文件的 sha256。`check.py` 在 G1 新增三类门禁：frozen copy 的路径不以 `..` 或 `/` 开头且 sha256 等于 `frozen_sha256`；`target-gen/` 文件集与 ledger 一致；逐个 sha256。
2. **包内其他指向包外的路径已检查。** `check.py` 的 `'../../../spec/observation'` 相对 `proof/bridge/Lanes/`，解析为包内的 `spec/observation.v`（G3 对它的检查在搬动后的运行里 PASS）。包内剩余的包外路径只有：ledger 里的 XNNPACK 固定版本与共享工具链（QCP、zig、qemu，属于仓库级工具，设计上就在包外）；开发脚本 `difftest/run_rvv.sh`、`run_rvv_mem.sh`、`check_consts.sh` 与 `target-gen/env.sh` 里指向原 `work/` 的绝对路径（check.py 不运行它们，不影响搬动）；一个遗留的编译产物 `proof/bridge/Lanes/.RvvLists.aux`（v2 起就有，被固定文件集的门禁不涉及）。
3. **【超出你列的范围，需监督者留意】qemu 7.2 崩溃重试（`check.py` 的 `run()`）。** 第一次搬动运行（`move2`）在 G7b 失败：`rvv_mem` VLEN 256 在 qemu 7.2 下输出与存档不同。我复现为模拟器本身段错误（rc=139，输出为空）：8 路并行、各 100 次共 800 次运行中出现 2 次（约 0.25%），串行 40 次没有出现；`logs/flaky*.log`。一次完整运行里有十几次 qemu 7.2 调用，不处理的话约百分之几的完整运行会因此误败。现在只在 qemu 进程返回 139 或 -11 时重试，总共最多 3 次；正常退出但输出不同、或其他非零 rc，一律不重试，仍然失败。每次重试在日志里打印 `NOTE qemu crashed …`，并写入 `status.json` 的 `qemu_crash_retries`（本次为空，没有发生重试）。门禁要求没有放宽：通过仍然要求 rc=0 且输出逐字节相同。
4. **【超出你列的范围，需监督者留意】阶段并行（`check.py`）。** 完整串行运行墙钟约 8000 s，超过本会话单个后台任务 7200 s 的上限，前两次搬动运行（`move1`、`move3`）都在 x86 chunk 全部通过之后被上限杀掉（298 项 PASS，0 FAIL，但没有跑到 x86 `Final.v`、cmp 和 spec）。`move2` 因我没有显式给时限，被默认的 600 s 杀掉。现在 rvv（接着 cmp）与 x86 两个阶段并发，`--jobs` 预算拆成 12 与 20，总数仍是 32；spec 阶段依赖前三者，最后用 32 运行。各阶段目录互相独立，门禁内容、顺序之外的任何判定都没有改动。
5. **阶段并行带来的度量修复。** 阶段并行后，`move4`（rc=1）唯一的 FAIL 是 `U(x86) QCP CPU time 12481 s <= 7200 s cap (wall 1767 s)`：x86 QCP 的 CPU 时间用 `RUSAGE_CHILDREN` 度量，这是进程级的，把并发的 rvv/cmp 阶段的 coqc 也算进去了。我改成在 `qcp_rvv.py` 的 `sh()` 里用 `os.wait4` 记录每个子进程自己的 CPU 时间（含它等待过的后代），`qcp_x86.py` 读取这个值。这个 CPU 上限是我自设的资源预算，不是语义门禁。小测试 `scratch/shtest.py`：两个并发的燃烧进程分别测得 2.0 s 与 4.0 s，经 bash 的孙进程也被计入，rc 与超时行为不变。`move4` 其余门禁（338 项）全部 PASS，但它是修改前的运行，不作证据。
6. **重试记录。** `move1`（2 小时上限被杀，`logs/move1.log`）、`move2`（默认 600 s 被杀，且遇到 qemu 段错误）、`move3`（2 小时上限被杀）、`move4`（CPU 度量 FAIL，rc=1）都不是证据，只有 `move5` 是。一个 `setsid` 脱离的子进程在后台任务超时后也活不下来（`scratch/detach_test.sh`），所以不能靠脱离来绕过上限。

## 最终命令与证据（此前的运行 `runs/v3final2`，修改之前）

- 命令：`bash scratch/rc3.sh v3final2 --run-dir <work>/runs/v3final2 --jobs 32`。内部是 `unset VEKTO_TOOL_DIR` 后运行 `timeout 20000 python3 -u f32-vsigmoid-v3/proof/check.py --run-dir <work>/runs/v3final2 --jobs 32`。没有任何 `--update*` 一类开关（G0 会拒绝这类开关）。
- 日志：`logs/v3final2.log`，末尾 `RESULT: PASS` 与 `EXIT rc=0`。运行目录 `runs/v3final2`（运行前不存在，由 check.py 新建）。
- `runs/v3final2/status.json` 记录了完整命令行、rc=0、`jobs=32`、`failed_gates=[]`、四个阶段全部完成、`check_py_sha256`（`29674892…59e`）、规则工具三个文件的 sha256、`VEKTO_TOOL_DIR_set=false`。运行结束后包内文件没有再被改动（`find -newer status.json` 为空，`check.py` 与工具的 sha 与 status.json 一致）。
- 墙钟 7990 s（2 小时 13 分）。主机负载很高（load average 约 290），墙钟被放大。x86 QCP：CPU 1416 s，墙钟 1422 s。RVV QCP（三个 VLEN）墙钟 175 s。最慢的 x86 chunk c029 墙钟 2384 s。
- 各阶段规模与 v2 完全一致：RVV 167 VC/11 策略（三个 VLEN，84 chunk）、x86 836 VC/13 策略（70 chunk）、cmp 30 VC/4 策略、spec 10 VC。五个阶段的 QCP goal sha256 与 v2 逐个相同（RVV 128：`62203a54…`，256：`9a7ae061…`，512：`d737ce28…`，x86：`d89a00cf…`，cmp：`9f35c8cf…`，spec：`04f89ad1…`），说明换成 v1.13 工具没有改变被证程序。
- `Print Assumptions`：各 `Final.v` 只出现白名单中的公理（G4 门禁，白名单 `proof/assumptions-allowlist.txt`）。没有 `addr_of_arrow_field_inv` 一类禁用公理（门禁按白名单判定，这一条不在白名单内）。

## 本轮修改（对应审计条目）

1. **合同比较改为完全相等（`proof/lib/qcp_spec.py`）。** 旧的 `contract_consistency` 只做子串检查，已删除。新增 `contract_tokens(text, fname)`：从 QCP 实际读入的 flat 文件里取出 `<返回类型> 函数名(形参) /*@ … */`，用 `\w+|\S` 切词（只归一化空白），并且必须带上函数名和签名。`SpecStage.callee_contracts` 对 spec.c 的五个被调函数逐个做三项检查：恰好找到一份；与 `proof/bridge/bridge.c` 里的合同相等；与 QCP 读入的 spec flat 文件里的声明相等。对三个有证明函数体的被调核（AVX 核、RVV 核×三个 VLEN、`compare_outputs`）还要求"证明时用的合同"（各自的 flat 文件）与 bridge、spec 三方相等。门禁在最终运行里全部 PASS（见 `logs/v3final2.log` 中 `PASS B contract of …` 共 15 条：5 个条目 × 三项检查）。
   - 负控制：`scratch/ctest2.py`，输出 `logs/v3-contract-negcontrol.log`。对每个合同在合同文本内部做定点变异，全部被检出（`equal? False`）：`batch != 0` 改成 `>= 0`、`sigm_avx` 与 `sigm_rvv` 互换、`% 4` 改成 `% 2`、`__return == 1` 改成 `0`（比较器）、函数改名、多加一个前置形参。未变异时相等为 True。（`scratch/ctest.py` 是我早先的粗糙版本，其中两项变异没有命中文本，"True" 不能当作证据，不引用。）
2. **差分测试在门禁里真的重跑（`proof/check.py` 的 G6）。** 重新运行 `gen_pool.py`、AVX 原生 `avx_ops.c`（`gcc -O1 -mavx`）和 RVV `rvv_ops.c`（zig riscv64，qemu 7.2 与 11.1.3，VLEN 128/256/512），把新输出与包内 `.out` 比较，再对新输出运行 `gen_coq.py`，把重新生成的 `DiffData.v`、`DiffCheck.v` 与 `difftest-summary.json` 逐字节与包内文件比较，不再只比旧输出哈希。ledger 的 `spec_files` 重新固定（59 项，含新增的差分测试文件）。
3. **规则工具入包并钉死 sha256。** `tools/rvv_ptr_lower/` 是仓库里 v1.13.0 的逐字节副本：`rvv_ptr_lower.py` `6c617159…d68d13`，`config.json` `40a20251…ab69`，`stub-include/pthreadpool.h` `f117dc82…4c1`。ledger 新增 `vendored_tool` 块，`qcp_stage` 与 `qcp_stage_x86` 的工具记录为 `rvv_ptr_lower 1.13.0`。`qcp_rvv.py` 用包内路径并以 `python3 -I` 调用；G0 门禁检查 `VEKTO_TOOL_DIR` 未设置，并校验包内工具文件集与 sha256。正式运行没有设置 `VEKTO_TOOL_DIR`。
   - v1.13 与 v2 所用 v1.10 的输出：`.lowered.c`、`.normalized.c`、`qcp_x86_ptr_ops*.h` 逐字节相同，只有 `*.lowering.json`/`*.normalization.json` 里的版本字符串不同（`scratch/cmptool.sh`）。`proof/lowered/` 已换成 v1.13 的输出，并由 check.py 在运行中重新生成再比对。
4. **`status.json` 与 `--update*`。** `check.py` 在 G0 拒绝 `--update*`、`--regen*`、`--accept*`；每次运行结束写 `<run-dir>/status.json`（内容见上）。
5. **B1 扫描。** 命令：`python3 build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py runs/v3final2`（输出 `logs/v3final2-b1scan.log`）。结果：`TOTAL: 3004 VCs, 11786 LHS atoms examined, 0 VCs with duplicate-address LHS in 18 files`。涵盖 `runs/v3final2` 下全部 goal 文件（RVV 三个 VLEN、x86、cmp、spec，以及策略 goal 与 `coq/` 里的副本）。该工具统计的 VC 数（如 x86 899）大于 check.py 的 VC 数（836），因为它按定义计数、包含辅助 VC，不是不一致。工具的限制：地址相等按空白归一化后的文本判断；数组与用户谓词不检查。扫描结果为 0，所以没有发现 B1 的症状；`proof/bridge/bridge.c` 里没有 `where` 注解。
6. **QCP CPU 时间上限（`proof/lib/qcp_x86.py`）。** 我在 round 1 自设的 `QCP_CPU_CAP = 1800` 是资源预算，不是语义门禁。第一次 v3 完整运行（`logs/v3final.log`，run dir `runs/v3final`）在 x86 QCP 上测得 CPU 1917 s（同一输入，同一 goal sha），触发了这个自设上限，此时机器负载约 290，v2 当时测得 1311 s。我把它改成监督者规定的整核 QCP 上限 7200 s，并废弃该次运行，从新的空目录重跑（即 `runs/v3final2`，本报告的最终证据）。该上限不影响任何证明内容。这次重跑的 CPU 为 1416 s。

## 内存与时间

本轮没有改变任何 goal、chunk 或 Coq 文件（goal sha 与 v2 相同），所以单文件 coqc 的内存实测沿用 v2 轮次的 `prlimit --as=34359738368` 加 `/usr/bin/time -v` 结果（`logs/mem-*.time`，全部 rc=0）：x86 `unit_goal.v` 5.49 GB/7:12，x86 最慢 chunk `c029` 4.73 GB（CPU 2356 s），x86 `Final.v` 2.47 GB，RVV `kernel_goal.v`（VLEN 128）2.58 GB，RVV `Final.v` 2.03 GB。没有文件接近 32 GiB 或 7200 s。这些数是上一轮的实测，不是本轮重测；本轮 `check.py` 没有加 `prlimit`，运行在 256 GiB cgroup 内通过，没有 OOM。

## 修改清单

- **规则工具输出**（`proof/lowered/`）：v1.13.0，`rewrites` 与 `rejections=0` 与之前相同，没有手工补丁，没有 `manual-rewrites/`。
- **新增条件：无。** `ledger.json` 的 `conditions` 为空，`spec.c` 没有 `[VEKTO-C-候选]` 标记。输入域为两个核自己的断言：`batch != 0`、`batch % 4 == 0`、三个缓冲区互不重叠。
- **观察关系**：`same_bits`（比特相同或两边都是 NaN），未变。
- **新增 shim：无。** 合同库（`contracts/`）未变。
- 开发脚本 `difftest/run_rvv.sh`、`run_rvv_mem.sh`、`check_consts.sh` 里的 v2 路径改为 v3（仅开发用，不属于门禁）。

## 发现的问题与说明

1. v2 的合同一致性检查确为子串检查，不能保证相等；v3 已修，且有负控制证据。v2 的 `runs/final` 不再算证据。
2. 以下限制与 v2 报告相同，没有变化：`__m64` 用 `typedef float __m64;` 建模（`_mm_storel_pi` 的 Ensure 写 `p@pre + 2 * sizeof(float)`）；QCP 不支持科学计数法，`gen_units.py` 用精确十进制写出 float 字面量；NaN 的符号与 payload 不被观察；`qcp_bits32`（`bits_of_fp32`）只有 witness 一项作为证据，按监督者批准的方案处理；`vsetvl` 的合同是关系 `vsetvl_rel`，差分测试对它只是关系检查。
3. 重试记录：`v3lane`（只跑 lane 层的 rc=3 部分运行）第一次因我用 heredoc 把 `!=` 写成 `\!=` 造成 `check.py` 语法错误，rc=1，改后重跑通过；`v3final`（第一次完整运行）因上面第 6 点的自设 CPU 上限失败，已作废。最终证据只有 `v3final2`。
4. 没有发现 QCP 缺陷或 bug 线索，没有反例。

## 下一步

无。待监督者复检：从空目录运行 `python3 f32-vsigmoid-v3/proof/check.py --run-dir <空目录> --jobs 32`，本机当前负载下墙钟约 2 小时 15 分。
