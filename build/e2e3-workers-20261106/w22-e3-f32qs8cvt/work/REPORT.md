# W22 报告：E3-23 f32-qs8-vcvt NEON(neonv8-u32) ↔ RVV(rvv-u2v)

## 结论

**反例（原版不等价，两个精确反例，已在真实内核上复现）＋ 在条件 C-1、C-017 下 A ≡ B 已完整证明（RVV 整核 ×3 个 VLEN、NEON 整核、spec.c 比较器，全部由 `proof/check.py` 一次跑通，rc 见"最终结果"）。**

- 原版主结果：**不等价**。
  - CEX-1：scale = 1.0、zp = 0、x = qNaN：NEON = 0，RVV = −128（NaN 差异，XNN-005 族）。
  - CEX-2：scale = 1.0、zp = 32641、x = −65536.0：NEON = −127，RVV = −128（NEON 的 `vqaddq_s16` 在 int16 域饱和；XNNPACK 的 `check_zero_point` 已挡住此参数）。
- 条件结果（**比原规格窄**）：
  - **C-1**：`output_zero_point ∈ [−128,127]`（监督者 11-08 采纳，`[VEKTO-C-候选]`）。
  - **C-017**：输入无 NaN（用户 P-NaN 决定；`[VEKTO-C-017]`）。**无简单修复**，判断见"P-NaN：是否有简单修复"一节。
- 在 XNNPACK 可达参数下，对全部 2^32 个 float 比特模式穷举：两核唯一的差异就是 NaN 乘积，非 NaN 差异为 0。

## 最终命令、退出码、运行目录

```
cd work
timeout 36000 python3 proof/check.py --jobs 32 --run-dir /tmp/vk-w22-e3-f32qs8cvt/claude-2069/rd-final   （run-dir 事先不存在，从空目录起）
```
- 退出码、门禁数：见下方"最终结果"。
- 日志：`logs/check-final.log`；运行目录内的 qcp/coqc/chunk/scan_goal 日志归档在 `logs/final-run/`。
- Coq 并发 `--jobs 32`，没有 OOM，没有降低并发。QCP 整核符号执行：NEON 约 10 分钟，RVV 每个 VLEN 约 2 分钟，spec 单元约 1 分钟（负载 ~250，机器很忙）。
- 重试记录：
  1. 首次完整跑（`logs/check-full.log`）：2 个门禁失败（rc=1）——(a) 我写的 `qcp_assert` 声明门禁检查位置错（该声明来自 shim 头文件 `contracts/neon/include/assert.h`，已改为核对该头文件与规则工具输出两处）；(b) `Print Assumptions` 出现新的 QCP 公理 `SeparationLogic.Snaive_C_Rules64.addr_of_arrow_field`（NEON 内核的 9 个 VC 读 `params->scalar.*` 时用到），已由用户批准并进入 STANDARD 白名单（监督者 11-09 通知）。
  2. 第二次完整跑在中途被我停掉（收到 P-NaN 通知后要改 spec.c 的标记与 ledger，旧结果不能作证据），无残留进程；
  3. 本轮 `rd-final` 为最终结果。
  4. 更早：`--lane-only` 试跑曾因我自己加的 `timeout 550` 而中断，不算失败。

## check.py 的门禁

| 阶段 | 内容 |
|---|---|
| G1 身份 | `impl/` 两个内核与 XNNPACK 867d5a34 原文件逐字节一致（sha 记入 ledger）；ledger 中 114 个 pinned 文件的 sha |
| G2 调用闭包 | 两个内核都不调用任何非 intrinsic 函数（无 `xnn_*` wrapper，`trivial_forwarders: none`）；两个 ISA 的每个 intrinsic 都在 `contracts/intrinsics.json` 里有函数式合同（RVV：10 个；NEON：18 个，含 13 个数据搬运类 intrinsic 的列表级合同）、具名 Coq 函数／列表函数、差分用例与引理 |
| G3 差分 | 重新运行 lane/mem/NEON-list 差分（NEON qemu 7.2/11.1.3；RVV VLEN 128/256/512 × qemu 7.2/11.1.3），与存档逐字节一致；重新生成的 Coq 数据与检查文件逐字节一致 |
| G4 Coq | 无 Admitted/Axiom/Parameter/Hypothesis；lane 库按依赖序并行编译；`Print Assumptions` 只允许白名单公理 |
| G5 非空性 | `Witness.v`：45 个 float、scale = 1/0.0235、zp = −77；真实两核在 11 个配置上都输出 Coq 算出的 WOUT；`SpecWitness.v`（见 S-spec）|
| G6 反例 | 两个反例在全部配置上复现，常量与 `cex/Cex.v` 一致 |
| S-rvv | 规则工具重新改写 RVV 内核（lowered sha = ledger）；StrategyCheck；B1 扫描；VLEN 128/256/512 各一次 QCP 整核符号执行 + 全部 witness 证明 + `Final.v`（`Module Checked : VC_Correct`）|
| S-neon | gcc -E（shim 头文件 + 逐字节原版 `impl/` 内核）→ 规则工具 `--isa neon --preprocessed --config config-neon-xc.json`（config sha 记入 ledger）→ 输出与存档逐字节一致 → 加合同后的 `kernel.c` 与工具输出逐 token 相同（仅增 `/*@ ... */` 注解、前端头与合同库）→ QCP 整核符号执行（rc=0）→ 策略 StrategyCheck → 118 个证明块 → `Final.v`：235 个 VC 字段全部有证明，`Print Assumptions` 259 块 |
| S-spec | `spec.c` + `bridge.c` + `compare.c` 生成单元（只有 `compare_outputs`、`equivalent` 两个函数体，两个内核以合同进入；合同与内核单元所证的逐字相同）→ QCP（rc=0）→ 17 个 VC 字段全部证明；`SpecWitness.v`：具体输入满足 `equivalent` 的全部 13 个纯前置条件（含 C-1、C-017，在 Coq 里证 `no_nan_prod`）且 `outputs_related`，并与 spec.c 的 Require 逐条对照 |

### B1 扫描（COMMON-RULES 要求）
命令：`python3 proof/lib/scan_goal.py <goal.v>`（`proof/lib/scan_goal.py` 即 w18 的 `scan_goal.py` 副本，由 check.py 对每个 goal 文件调用）。
结果（每一项都是 0 个 LHS 地址重复的 VC）：
- NEON 整核 `kernel_goal.v`：279 VC、1142 个 LHS 点到原子；NEON 策略目标：24 VC；
- spec 单元 `flat_goal.v`：24 VC、106 个 LHS 原子；
- RVV：VLEN 128/256/512 各 63 VC、318 个原子；策略目标 21 VC。
NEON 单元用 X-C 出参/指针形参形式，规避了 B1；全部写堆的被调用函数都是指针形参。

## 证明结构（一句话）
`spec.c::equivalent` 依次调用 NEON、RVV 两个内核（只用合同），再调 `compare_outputs`。NEON 合同（输入多留 4 个 float，输出 `cvt_neon_list(zp,sc,sublist(0,n,A))`）与 RVV 合同（输出 `cvt_rvv_list(zp,sc,A)`）分别由两个整核单元证明；`spec_proof.v` 用 Coq 定理 `neon_list_eq_rvv_list`（在 C-1、C-017 下 `cvt_neon_list = cvt_rvv_list`）把两个输出列表等同起来，满足 `outputs_related`（逐元素相等，`spec/observation.v`）。

## P-NaN：是否有简单修复
**判断：没有简单修复，采用 C-017。** 理由：
- 观察到的分歧：NaN 经 NEON 的 FCVTNS 变 0，再 +zp（饱和）；RVV 内核先 `vfmax_vf(x, lo)` 再 `vfmin_vf(·, hi)`，`vfmax/vfmin` 在一个操作数为 NaN 时返回另一个操作数，NaN 被钳到下界 −128。
- "交换钳位操作数顺序"无效：真实 qemu 实测（`dev/nan_swap/t.c`，`logs/nan-swap.log`）操作数互换结果仍是 −128；先 min 后 max 则 NaN → +127，仍不等于 NEON 的 sat(zp)。
- NEON 内核根本没有浮点钳位（靠 vqmovn/vqadd 的整数饱和），要让 NaN 一致，必须在某个内核里加新指令（RVV：`vmfne` 取掩码＋合并/`vfmerge` 把 NaN 变 0；NEON：`vmaxnmq/vminnmq` 两条钳位且还要确定 NaN 的目标值）。这已不是"最小改动"，也需要先决定 NaN 的定义结果。故不做变体 `variants/`。
- 在 XNNPACK 可达参数下的唯一差异就是 NaN。原版 A≢B 仍作为主结果，条件结果标 `[VEKTO-C-017]`（结论比原规格窄）。

## 条件与前提（`spec.c`，待监督者审核）
- C-1：`output_zero_point ∈ [−128,127]`。依据：XNNPACK `src/tensor.c:50-66`（`check_zero_point`，tensor.c:332/375/540 调用）拒绝 qint8 范围外的零点；`microparams-init.c:1143-1144` 以 int16 存 1/output_scale 与已检查的零点。证明实际只需要 [−32640,32640]（`neon_eq_rvv_wide`）；zp = 32641 即为 CEX-2（`Cex.v: not_equivalent_wide_zp_nonnan`）。
- C-017：`no_nan_prod(scale, input[0..batch/4))`（见上）。`Cex.v: not_equivalent_int8_zp`、`not_equivalent_unconstrained` 保留原版不等价。
- **需监督者审核的合同前提（不是 XNNPACK 条件，是 QCP 建模前提）**：
  1. E-addr：`0 <= input && input + 4*((batch>>2)+4) <= 2*INT64_MAX+2`。QCP 把它再乘 sizeof(float)，所以比必要的强；
  2. `0 <= batch`（size_t 非负）、`batch <= INT64_MAX`；
  3. 两个输出缓冲区互不相交（分离合取）；输入多 4 个 float 的可读空间（NEON 内核 `XNN_OOB_READS`），其值不影响结果。
- 环境前提（ledger）：NEON AArch64、FPCR.RMode = RN、FZ = 0；RVV 1.0、frm = RNE、`vsetvl` 三段非确定模型、尾部任意、VLEN 128/256/512 各检查。

## 修改清单
- 规则工具输出：`proof/lowered/rvv/*`（rvv_ptr_lower 1.11.0 的输出，当前仓库版本重跑输出逐字节相同）；`proof/lowered/neon-xc/*`（`unit.i`、`unit.normalized.c`、`qcp_neon_ptr_ops{,.proto}.h`、两个 json；138 处改写，0 拒绝）。没有手工补丁，没有 `manual-rewrites/`。
- shim：`contracts/neon/include/`（`arm_neon.h`、`assert.h`、`stddef.h`、`stdint.h`、`src/xnnpack/{common,intrinsics-polyfill,microparams,vcvt}.h`，只含 XNNPACK 原头文件中内核用到的部分；`unit.c` 只是对原版 `.c` 的 `#include`）。
- intrinsic 合同库（每 ISA 一个，sha 在 ledger）：NEON `contracts/neon/decls.h.in`（21 个 `qcpo_/qcp_` 合同）、`frontend.h.in`、`NeonLanes.v`、`NeonLists.v`；RVV `contracts/rvv/*`、`RvvLanes.v`、`RvvLists.v`、`Vsetvl.v`。忠实性证据是差分测试（不是证明）：lane 级 587452 个用例；mem/vsetvl 808 个用例；NEON 数据搬运类 intrinsic 列表级差分 `difftest/neon/neon_lists.out`，在 qemu-aarch64 7.2/11.1.3 上一致，Coq 里 `nok_<op>` 检查。
- 证明脚本：`proof/lib/genneon.py`（把每个 VC 的证明拆成 118 个并行块）、`gen_neon_unit.py`、`gen_bridge_unit.py`、`gen_spec_final.py`；`proof/coq/CvtNeon/*`、`CvtBridge/spec_proof.v`、`proof/lib/neon_manual/*.txt`（5 个 VC 的手写 tactic 文本，随包 pin）。
- 新增条件：C-1、C-017；没有弱化规格；无 Admitted/Axiom/Parameter；`Print Assumptions` 只出现白名单公理（含用户批准的 `addr_of_arrow_field`）。
- 无新增 `xnn_*` shim 函数体。

## 发现的问题（QCP 缺陷／使用坑）与下一步
QCP/工具问题（均已绕过，未改 QCP）：
1. 局部变量为含 float 数组字段的结构体时，类型推断失败；
2. 求解器不能从 `batch % 4 == 0 && batch != 0` 推出 `0 < batch/4`（需 `Z.div_mod` 提示），也不能反驳 `0<batch<4`；
3. 策略里写 `infer(q == pointer_offset(p,4,float))` 会让策略检查挂死（用共享的 `?p` 模式）；
4. 循环不变量用析取会破坏入口验证；
5. 求解器会用 `var == expr` 等式改写被调函数的项；
6. void 类型与带类型的 `pointer_offset` 不统一，嵌套 `pointer_offset` 不会展平；
7. 解析器拒绝 ≥ 2^63 的字面量（要写成 `2 * INT64_MAX + 2`）；
8. 纯 `lia` 在含 `mod` 的目标上失败；`entailer!` 在巨大的 neon 项和 batch 假设上挂死（需 `abs_lists`/`ghostP`）；
9. 生成的 `kernel_proof_auto.v` 全是 Admitted（只能用我们的证明）；
10. `outputs_related` 作为不透明谓词时，比较器的 Require/Inv 必须带 `X == Y`；调用方的 `X == Y` 合一会把被调列表代入，而真正的义务以纯目标形式给出。
下一步：监督者审核 C-1、C-017 与上述合同前提；NaN 按用户 P-NaN 决定处理（bugs 目录的记录由监督者处理，我没有改仓库其他文件）。
疑似 bug 线索（已记）：zp ∈ {32767, −32768} 等越界零点处 NEON(int16 饱和) 与 RVV(32 位加再截断) 行为不一致，但 `check_zero_point` 已挡住，不是 XNNPACK 可达缺陷。

## 目录（交付）
`impl/`、`spec.c`、`spec/observation.v`、`proof/bridge/`（`bridge.c`、`compare.c`、`SpecWitness.v`、`lanes/*.v`）、`proof/lowered/{rvv,neon-xc}`、`proof/c/{CvtRvv,CvtNeon}`、`proof/coq/{CvtRvv,CvtNeon,CvtBridge}`、`proof/lib/`、`proof/assumptions-allowlist.txt`、`proof/check.py`、`contracts/`、`difftest/`、`cex/Cex.v`、`ledger.json`、`dev/`（作者用的一次性脚本，不是门禁）、`scratch/`（开发期产物，可删）。

## 最终结果
`python3 proof/check.py --jobs 32 --run-dir /tmp/vk-w22-e3-f32qs8cvt/claude-2069/rd-final`（空目录起）：输出 `RESULT: PASS`，**rc=0**，351 个 PASS、0 个 FAIL（`logs/check-final.log`；运行目录日志存档于 `logs/final-run/`）。包含 S-rvv（VLEN 128/256/512）、S-neon（235 个 VC 字段）、S-spec（17 个 VC 字段 + SpecWitness）全部阶段。运行后无残留 coqc/qcp/qemu 进程。
- 保留的开发期目录 `scratch/` 仅供 `dev/mkledger.py` 重新生成 ledger 用，check.py 不依赖它；`dev/mkledger.py` 是生成 ledger 的作者脚本，ledger 的 sha 都由 check.py 重新核对。
- 提醒：`spec.c` 里 C-2 的标记已改为 `[VEKTO-C-017]`（C-1 仍为 `[VEKTO-C-候选]`）；ledger 条件 id 对应改为 `C-017`。

---

# v3 补充（监督者 11-09 14:30Z 复检后的两项门禁最低要求 + 搬动测试）

**结论：已补齐，`work/pkg-v3/` 为交付目录（证明未改）。** 搬动副本 `work/pkg-v3-relocated/`（与 `pkg-v3` 逐字节相同，`diff -r` 无差异）从空目录跑 `check.py --jobs 32`：`RESULT: PASS`，**rc=0，373 个门禁全 PASS、0 FAIL**，`status.json` 中 `passed=true, partial=false`。

最终命令（运行目录事先不存在）：
```
python3 -B pkg-v3-relocated/proof/check.py --jobs 32 --run-dir /tmp/vk-w22-e3-f32qs8cvt/claude-2069/rd-v3-reloc
```
日志 `logs/check-v3-relocated.log`；`status.json` 存档 `logs/v3-run/status-full.json`；运行目录日志 `logs/v3-run/`。证明脚本、QCP 单元、VC 数（NEON 235，spec 17，RVV 各 VLEN 同前）都没有改动。

## 1. 合同逐字相等（要求第 1 条）→ 新门禁 G7（`proof/lib/contract_eq.py` + `check.py::contract_equality`）
- 比较对象是 **QCP 实际读到的输入文件**（`gcc -E` 之后）：RVV 三个 VLEN 的单元、NEON 单元、spec 单元；另外与 `bridge.c` 比。取出的是整段声明：返回类型、函数名、参数表（含参数名与限定符）、`/*@ With … Require … Ensure … */`，以及结尾符号（bridge/spec 为 `;`，kernel 单元为 `{`）。
- 规范化只有空白：空白串被删除，除非删除会把两个记号粘成别的记号（词-词、运算符-运算符）。不是子串检查，也不是只靠函数名。
- 结果：`bridge.c` == spec 单元，**完全相等**（两个 kernel 各一条，无任何放宽）；kernel 单元 == spec/bridge，**只忽略 `restrict` 一个记号**。原因（如实说明）：kernel 单元的前端头文件 `#define restrict`（QCP 的 C 前端没有 restrict），所以 kernel 单元里 params 参数没有 `restrict`，而 bridge.c/spec 单元保留它。门禁另外断言合同的注解部分不含 `restrict`，所以这个放宽不会掩盖注解差异。这一点请监督者确认可以接受；如果要求连 `restrict` 也要逐字相等，需要把 bridge.c/spec 的 `restrict` 删掉（会改 spec 单元，要重跑 spec 阶段）。
- **变异检查**（每个 kernel 12 个变异，两侧各 6 个）：改 Require 里一个数字、`<=`→`<`、函数名最后一个字符、Ensure 里的 `cvt_*_list` 一个字符、去掉 `const`、With 变量名一个字符。**全部被拒绝**（函数名变异表现为"找不到声明"，也算拒绝）；另有空白变异（换行、制表符、逗号前空格）仍判相等（正对照）。

## 2. 命令行与部分运行（要求第 4 条）
- `status.json` 写进 run-dir，每条退出路径都写（包括 FAIL、崩溃、partial）：完整命令行与 argv、cwd、包路径、run-dir、jobs、partial、stages、全部门禁结果、计数、`passed`、`rc`、check.py 与规则工具与 ledger 的 sha256。
- 参数严格：未知参数（含任何 `--update*`）直接 exit 2；run-dir 非空 exit 2（实测，见下）；`--jobs` ≠ 32 会加一条失败门禁。
- 部分运行：`--lane-only`、`--stages` 一律 `partial=true, passed=false, rc=3`。实测 `--lane-only`：251 个门禁全 PASS，但 `RESULT: PARTIAL RUN … exit 3`，`status.json`: `partial: true, passed: false, rc: 3`（`logs/v3-run/status-laneonly.json`，日志 `logs/check-v3-laneonly.log`）。`--update-ledger` 和非空 run-dir 的拒绝也已实测（exit 2，没有创建 run-dir）。

## 3. 规则工具钉 sha256（要求第 5 条）
- 工具副本放进包内 `tools/rvv_ptr_lower/`（`rvv_ptr_lower.py`、`config.json`、`config-neon-xc.json`、`stub-include/pthreadpool.h`），ledger 记 sha256，`check.py` 门禁核对：`rvv_ptr_lower.py` = `6c77a19e228a2aa81c48b4f7a8b389049a0a22391b25d9390ef63ff90e5fedd3`（v1.14.0，与监督者给的值一致），版本字符串也核对。工具调用时设 `RVV_PTR_LOWER_REPO`，结果不依赖包放在哪里。
- 换成 v1.14.0 后输出只差版本号：`lowered.c`、`unit.normalized.c` 等逐字节相同；`*.lowering.json`/`ptr_ops` 头注释只差版本字符串（`dev/v3_ledger.py` 逐项断言"只差版本行"后才替换存档）。因此**没有重证**。ledger 里 RVV 的 `ptr_ops` sha 也纳入了门禁。

## 4. 搬动测试与重试记录
- 第一次后台运行被工具的默认 10 分钟后台上限杀掉（不是门禁失败）；之后后台任务都显式给了 `timeout` 参数（完整运行 7200 s）。
- 第二次完整运行（搬动副本）失败于 `S-rvv rule tool re-run`：包内工具副本缺 `stub-include/`（`@tool/stub-include` 相对工具目录解析），并且 `check.py` 的崩溃钩子里用了 `__file__`（解释器退出时不可用）。已修：把 `stub-include/pthreadpool.h` 放进包内并钉 sha256，`kernel_run.py` 改用包内副本，`CHECK_PY` 在启动时保存。日志 `logs/check-v3-relocated.attempt2-toolfail.log`。
- 第三次（最终）：rc=0，见上。lane-only 的第一次尝试因 run-dir 被我自己的清理命令竞争而被新规则拒绝（exit 2），重跑后得到上面的结果。
- 本包仍依赖仓库里的环境：QCP/Coq（`env-exec.sh`）、zig/qemu、`benchmark/XNNPACK`（均为 ledger 里的绝对路径，属环境，不属包内容）。运行后无残留 coqc/qcp/qemu 进程。
