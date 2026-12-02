# W15 E3-36 f32-vcopysign NEON ↔ AVX ↔ HVX 报告（第 5 轮）

## 结论

**完成。** 三个原版整核 `xnn_f32_vcopysign_ukernel__{neon_u8, avx_u16, hvx_u128}` 在 `spec.c::equivalent` 下逐比特等价；从空目录运行 `proof/check.py --jobs 32` 得到 **rc=0**，`status.json::passed=true`，`pending=[]`，所有门禁为 true。本轮按监督者 11-09 10:25Z 的三项裁定处理完毕：G6 改用仓库规则工具 v1.14.0（R43），HVX 五个 wrapper 加了专门的差分测试门禁，C-016 标记改为 `[VEKTO-C-016]`。

## 最终命令

```
cd work && bash dev/full.sh f7
  = python3 proof/check.py --jobs 32 --run-dir work/runs/f7      （run 目录事先不存在，无 --update* 或 --skip* 开关）
```
- 退出码 **0**；日志 `logs/check-f7.log`，状态 `runs/f7/status.json`（`command` 字段记录完整命令行，`dev_switches=[]`），用时约 55 分钟。
- 旧运行目录（c1–c5、f1–f6）和上一版报告的结论保留；f4 是上一轮的 rc=3 结果。
- 本轮的失败和重试：f5 在 QCP/Coq 阶段被工具调用的 10 分钟后台时限杀掉（我没有设 `timeout`，已用 `timeout=7200000` 重启，没有留下结果）；f6 一路通过，在我新加的 HVX wrapper 门禁处失败：wrapper `xnn_load_tail_f32` 的定义是 `) XNN_OOB_READS {`，门禁的正则没允许 `)` 与 `{` 之间的属性宏，门禁自己的缺陷，已修（`)\s*(?:\w+\s*)*\{`），在 f6 的现成产物上单独验证后重跑 f7。f1–f4 的失败见上一轮报告。

## 第 6 轮补充：包可搬动（监督者 11-09 12:10Z 复检失败的修复）

- **问题：** `proof/lowered/hvx/deps.json` 的键是相对仓库根的路径，包内文件的键因此带着包所在位置（`build/…/work/impl/…`、`build/…/work/tool/…/pthreadpool.h`），包换个目录 lowering 门禁就报 drift。
- **修复：** `proof/lib/deps_hvx.py` 多接收一个包根参数，包内文件的键写成 `<pkg>/` + 相对包根的路径，包外文件（XNNPACK 头）仍是相对仓库根的路径；sha256 值不变，仍逐字比较，比较逻辑没有放宽。`check.py::hvx_deps` 传入 `PKG`。重新生成的 `deps.json` 与旧版只差这两个键；`ledger.json` 随之重新生成（`dev/mk_ledger3.py`）。没有改其他内容（lowered 的其他文件、goal、证明、门禁逻辑都没动）。
- **搬动测试：** 要求的目录 `…/w15-e3-vcopysign/relocate-test/` 在 `work/` 之外，这个 worker 的沙箱对 `work/` 之外是只读的（`Read-only file system`），我没有绕过。改为复制到 **`work/relocate-test/`**（包根不同于原位置；复制时排除 `runs/`、`dev/`、`logs/`、`.build/`、`REPORT.md`；脚本 `dev/relocate.sh`），在其中从空目录 `out/r1` 运行 `python3 work/relocate-test/proof/check.py --jobs 32 --run-dir work/relocate-test/out/r1`：**rc=0**，`passed=true`，`pending=[]`，`status.json::command` 里的路径是搬动后的位置，所有门禁 true（与 f7 相同：828 VC 无同地址重复，difftest 14661/6644/4978 例 0 失败，123 个 Coq 模块，Print Assumptions 238/380/138/9）。日志 `work/relocate-test/out/check-r1.log`。如果监督者要在 `work/` 之外复核，把 `work/relocate-test/`（不含 `out/`）复制过去重跑即可。
- 后台长任务这次都显式给了 `timeout=7200000`。

## 门禁结果（`runs/f7/status.json::gates`，全部 true）

| 门禁 | 内容 | 结果 |
|---|---|---|
| identity | `impl/` 与 `SHA256SUMS`；tool、contracts、bridge、difftest、witness 等目录树 sha256 与 ledger 一致；包内规则工具与仓库 `tools/rvv_ptr_lower` 相同（`tool_equals_repository_copy=true`） | 通过 |
| lowering | 规则工具 **v1.14.0**（`rvv_ptr_lower.py` sha256 `6c77a19e…`，与监督者记录一致；`config-neon-xc.json` sha256 `df022550…`）：NEON `--isa neon --preprocessed --config config-neon-xc.json`，AVX `--isa x86 --preprocessed`，HVX `--isa hvx`；输出与 `proof/lowered/*` 逐字节一致，无 rejection。**check.py 里不再有任何文本替换步骤**（`draft_g6`、`unit-g6.c` 已删除，ledger 的 `draft_steps` 已删除），QCP 直接吃工具输出 | 通过 |
| qcp | 三个单元和 bridge 的 QCP 符号执行，goal 与 `proof/lowered/qcp/*` 一致 | 通过 |
| B1 扫描 | `python3 proof/tools/scan_goal.py --list <4 个 goal 文件>`：**`TOTAL: 828 VCs, 5279 LHS atoms examined, 0 VCs with duplicate-address LHS in 4 files`**，日志 `runs/f7/logs/scan_goal.log` | 通过 |
| call closure | 每个被调函数要么有证明过的函数体，要么在 ledger 记录 sha256 的合同库里；NEON/AVX 的 `xnn_*` wrapper 全部有证明过的函数体；HVX 的 `xnn_and_f32 / xnn_or_f32` 由 `proof/lib/fwd_check.py` 在预处理后机械确认是 `return INTRIN(形参原序);`；`__assert_fail` 合同为 `Require 0 != 0` | 通过 |
| contracts_equal | bridge/`spec.c` 里三个 kernel 的合同（带函数名与签名，仅空白归一化）与证明各 kernel 函数体时的合同完全相等；`equivalent` 在 `spec.c` 与 bridge 单元一致；AVX `mask_table_avx_f32` 字面量与 Coq 表一致 | 通过 |
| proofs | 123 个 Coq 模块从空目录编译，rc=0（NEON 33 块、AVX 31 块、HVX 11 块、bridge 与库） | 通过 |
| Print Assumptions | NEON 238、AVX 380、HVX 138、bridge 9 条，只出现白名单公理；`addr_of_arrow_field_inv` 未出现（门禁单独断言） | 通过 |
| 非空性见证 | `proof/witness/Bridge.v`：对 `equivalent` 前置条件给出具体输入（batch=4，缓冲区互不相交，数据为 +0.0，表 `-1×7,0×7`），`kernel_pre_satisfiable` 证毕，公理只有 `functional_extensionality_dep`、`sizeof_*_type` | 通过 |
| **hvx_wrapper_difftest（新）** | 见下"可信基" | 通过 |
| difftest | 重新生成 Coq 数据文件并重跑：NEON（qemu-aarch64，FPCR=0）**14661 例**、AVX（gcc -mavx 真指令）**6644 例**、HVX（qemu-hexagon 7.2 `-cpu v67`，真实 `f32-hvx.h` wrapper 函数体）**4978 例**，**0 失败** | 通过 |

"原版不等价"主结果：**不适用**。三个核预期并已证明逐比特等价，没有反例可复现（`status.json::original_not_equivalent` 如实记录）。

## 可信基（需要读者知道的、不是证明的部分）

- **HVX 五个 wrapper：`xnn_abs_f32`、`xnn_loadu_f32`、`xnn_storeu_f32`、`xnn_load_tail_f32`、`xnn_store_tail_f32` 的忠实性由测试保证，不是证明。** 它们在 HVX 合同库（`contracts/include-hvx/qcp_hvx_ptr_ops.h`）里是无函数体的函数式合同 `qcp_p_*`（返回值/写出 lane = 具名 Coq 函数 `hvx_abs_list`、`hvx_loadu_list`、`hvx_storeu_list`、`hvx_store_tail_list`）。依据：监督者 11-09 裁定，按"门禁最低要求"第 6 条，带函数体的辅助函数可以按无函数体合同使用，前提是差分测试执行原函数体并与合同比较。
  门禁 `hvx_wrapper_difftest`（`proof/check.py::gate_hvx_wrappers`，在 HVX 差分测试之后运行）检查：
  1. 测试 harness `proof/difftest/hw_hvx.c` 包含真实的 `src/xnnpack/simd/f32-hvx.h`，且既没有定义、也没有 `#define` 或赋值这五个名字；harness 里调用了它们；
  2. 编译器的依赖列表（`-MD`）把头文件解析到仓库 XNNPACK 的 `f32-hvx.h`，其 sha256 等于 ledger 记录值（`624823846a…`），且五个名字在依赖头文件中恰好各有一处定义，都在这个头里；
  3. 差分测试比较的 Coq 表达式必须包含各 wrapper 合同里出现的每一个具名函数（例如 `xnn_abs_f32` 的比较式是 `hvx_abs_list v1`；本轮把原先写成 `hvx_and_list … (hvx_splat_list …)` 的 ABS 比较式改成合同里的具名函数本身）；
  4. 每个操作的用例数 > 0（ABS 300、LOADU 256、LOADT 256、STOREU 256、STORET 992，全部 0 失败）。
  `status.json::hvx_wrapper_difftest` 记录了被比较的表达式和头文件 sha。
- NEON 与 x86 的 intrinsic 合同（每 ISA 一个共享库）同样只有差分测试作为忠实性证据：NEON 14661 例（qemu-aarch64），AVX 6644 例（gcc 真机 intrinsic）。HVX 的 `Q6_*` intrinsic 合同由 4978 例 qemu-hexagon 差分测试支持。
- QEMU 7.2 `-cpu v67` 运行 HVX 代码，没有实现 v68 以上；harness 只用 AND/OR/splat/向量访存指令。
- Hexagon 的 `size_t` 是 32 位，证明按 64 位建模；用到的 batch 值域内行为一致；shim/工具原型里 `unsigned int` 与 `size_t` 的差异由 check.py 显式容忍并记入 `call_closure.hvx_shim_size_t_params`。

## 规格与条件（`spec.c`）

- 观察关系：`outputs_related := Forall2 same_bits`（32 位模式逐比特相同，NaN 载荷、零符号都包含在内）。copysign 是纯位运算，P-NaN 不适用。
- **C-016 `[VEKTO-C-016]`**（已按监督者裁定改标记，`spec.c`、ledger 一致）：`mag`、`sign` 有 `batch/4 + 31` 个可读 float，每个输出有 `batch/4` 个可写 float，`batch>0`、`batch%4==0`、指针非空。依据：三个核都是 `XNN_OOB_READS`；`include/xnnpack.h:28-32` 的 `XNN_EXTRA_BYTES` 在 NEON/AVX 为 16（+3 / +7 个 float）、HVX 为 128（+31 个 float）；XNNPACK 断言 `batch != 0` 与 `batch % sizeof(float) == 0`。`spec.c` 与 ledger 分 ISA 写了各自的保证，共享的 `equivalent` 取并集（31）。
- **C-018 `[VEKTO-C-018]`**：`mag`、`sign`、三个输出两两不相交（分离合取）。**不覆盖原地调用**（输出等于输入）。
- **C-env `[VEKTO-C-环境]`**：AVX 核读文件作用域表 `mask_table_avx_f32[14]`，它是 AVX 合同、也是 `equivalent` 的一部分（只读，原样返回）。
- 环境前提（`ledger.json`）：AArch64 `FPCR.RMode=RN`、`FZ=0`、`DN=0`；x86 MXCSR RNE、DAZ/FTZ 关；HVX `__HVX_ARCH__=66`、向量 128 字节；`XNN_EXTRA_BYTES`：NEON/AVX 16、HVX 128。

## 修改清单（相对上一轮）

- **规则工具**：包内 `tool/rvv_ptr_lower` 由 v1.13.0 换成仓库 v1.14.0（未改动，`dev/sync_tool.sh` 复制；旧版备份在 `dev/old-tool-113/`）。用新工具重新生成 `proof/lowered/*`：相对旧输出只有三处文字差异，即版本号，和 R43 的 `-0.f → -0.0f`（NEON、AVX 的 unit，HVX 的 lowered.c）；**QCP 的 goal 文件（`proof/lowered/qcp/*`）与旧版逐字节相同**，所以所有证明原样适用（`dev/old-lowered-1130/` 保存旧输出，用 `diff -r` 核对）。R43 的输出能编过：之前的错误是 QCP 把 `-0.f` 输出成非法 token `0.`，现在 `-0.0f` 输出 `(0.0)`，整套 goal 编译通过（rc=0 的 123 个模块）。
- **check.py**：删除 `draft_g6` 步骤与相关常量，QCP 的注解输入改为直接读规则工具输出（`neon/tool/unit-neon.normalized.c`、`avx/tool/unit-avx.normalized.c`）；新增 `gate_hvx_wrappers`；ledger 去掉 `draft_steps`，`pending=[]`。
- **差分测试**：`proof/difftest/run_hvx.py` 把 ABS 比较式换成合同里的 `hvx_abs_list`，编译时加 `-MD -MF` 产出依赖文件，结果 JSON 增加 `exprs`；`proof/difftest/run_avx.py`（上一轮已改）先编译 `proof/bridge/CsAvx.v`。
- **ledger / 注释**：`libraries.hvx.tested_original_bodies` 记录五个 wrapper；C-016 状态改为 `[VEKTO-C-016]`；`proof/bridge/CsAvx.v` 第 17 行里关于 G6 的过期注释改为 R43 说明（只是注释）。
- 没有新增公理、`Admitted`、shim 函数体；没有改 `impl/`。

## QCP 缺陷

1. **G6（已由规则工具 R43 解决）**：QCP 2.1.4 把无小数位的 float 字面量（`0.f`、`-0.f`）输出成 `(fp32_of_real (0.))`，`0.` 不是合法 Coq token（`Lexer: Undefined token`），goal 文件编不过；`-0.f` 在 goal 里是 `fp32_neg (fp32_of_real (0.))`，符号没有丢（此前我写成"当成 +0.0"是错的，上一轮已更正）。最小复现保留在 `dev/negzero/`（`m.c`/`qcp.log`、`t1.v`/`t1.sh`、`real.sh`/`realn.sh`）。工具 v1.14.0 把它改写为 `D.0f`，现在不需要任何补丁。
2. **B1（按值结构体实参）**：已用 X-C 指针形参形式绕开；4 个 goal 文件 828 条 VC 无同地址重复（见上）。
3. QCP 对手写 manual 文件会生成 7 个 `*_split_goal_spatial` 的 `Proof. Abort.` 占位，不属于 `VC_Correct` 字段；`proof/lib/mk_manual.py` 只丢弃这个形状的占位，并在 check.py 里断言 goal 中没有对应 `Axiom`。

## 发现的问题与下一步

- 没有发现 XNNPACK 的 bug 线索：三个核对任意输入按位一致，已证明。
- 门禁的已知局限：`hvx_wrapper_difftest` 对"是否定义/重定义"做的是正则检查（去掉注释后），不是语法分析；我用 f6 的产物验证了正例，没有专门做反例变异测试。
- 进程清理：f7 结束后 `check.py` 已退出；f5 被时限杀掉时也没有 `check.py` 在运行。我看不到其他调用里的 `coqc`/`qcp`（每次工具调用的 PID 空间互相隔离），所以无法排除 f5 被杀后有残留，请监督者在宿主机上看一眼。各次运行没有 OOM。
