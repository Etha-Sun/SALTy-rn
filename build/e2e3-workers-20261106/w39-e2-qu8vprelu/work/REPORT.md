# W39 E2 qu8-vprelu / vpreluc / vrpreluc（AVX2 → RVV）报告（第二阶段，第 1 轮）

## 结论（第二阶段更新，2026-11-15）

**完成（待监督者复检与用户对下列"需要裁定"的项签字）：三个包 `pkg-vprelu`、`pkg-vpreluc`、`pkg-vrpreluc` 各自从空目录运行 `proof/check.py` 得到 rc=0**（十个阶段全部 PASS：identity、lowering、coq_core、difftest、bridge、witness、rvv_vc、avx2_vc、closure、contract_eq）。统一库 v1.7.0 补齐了第一阶段缺的 intrinsic；规则工具 v1.22.0，未用 R58，没有人工兼容补丁。HVX 不做（批准）。三个 kernel 在原版与 RVV 目标之间没有反例，也没有需要 C-017 的 NaN 差异。

最终命令（各包独立；每包约 33 分钟，`--jobs 32`，运行目录须为空）：
`python3 pkg-<k>/proof/check.py --run-dir <空目录> --jobs 32`（`<k>` = vprelu / vpreluc / vrpreluc；`/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh` 已在脚本内调用）。
运行记录：`/tmp/vk-w39-e2-qu8vprelu/claude-2069/final-<k>/status.json`（含完整命令行与各阶段结果），日志 `work/logs/final-<k>.out`。注意：中途因配额停止与误并发（后台作业的 PID 对后续调用不可见，同时起了多份 `run_all_checks.sh`，互相清了运行目录），最终记录以最后一次干净的顺序运行为准：vpreluc 15:46–16:18、vrpreluc 16:18–16:47（同一作业内顺序执行）；vprelu 因与其他作业重叠而在最后单独重跑，结果见文末"最终复跑"。

**监督者 11-15 的三项裁定已执行：** (1) 库 intrinsic 差分测试进了 `check.py`（阶段 `intrinsic_difftest`）；(2) B1 扫描进了 `check.py`（阶段 `b1_scan`，含负例）；(3) 人工 Assert / Inv 清单见文末"人工注释清单"。三个包都已按"各一次原位运行 + 一次拷贝到另一目录运行"重跑，全部 rc=0（见文末"最终复跑（监督者 11-15 裁定后）"）。

## 做了什么、没做什么（一张表）

| 项 | 状态 | 位置 |
|---|---|---|
| 源与注册位置、回退 scalar | 完成（PLAN §1，已批准） | `PLAN.md` |
| `REQUEST-INTRINSIC.md`（R1–R7、X1、X2，附库里已有的模型函数） | 完成 | `REQUEST-INTRINSIC.md` |
| 三个 RVV 目标：生成、差分、冻结 | 完成（1 次尝试） | `target/`、`difftest/harness.c`、`dev/*.sh`、`logs/dt-*` |
| 规则工具 v1.21.0 lowering（RVV×3、x86×3） | 完成，0 拒绝 | `dev/lower.sh`、`dev/lowered/`、`logs/lower-*` |
| 逐 lane 等价定理（AVX2 lane = RVV lane，三个 kernel） | 完成，白名单内公理 | `coq/*.v`，`dev/build_coq.sh` |
| 规格 `PreluSpec.v`（`prelu_list` / `preluc_list` / `rpreluc_list`） | 完成 | `coq/PreluSpec.v` |
| `spec.c`、`bridge.c`、`compare.c`、`observation.v`（三个 kernel） | 完成（由 `dev/gen_spec.py` 生成） | `dev/br/<k>/`、`spec/observation.v` |
| bridge 单元 QCP + Coq（三个，各 15 个 VC，全 Qed） | 完成 | `dev/run_bridge.sh`、`proof-src/`、`dev/brrun/<k>/` |
| B1 扫描（三个 bridge goal） | 完成，0 个重复地址 | 下文 |
| AVX2 单元（QCP 整核）与 RVV 单元（QCP，三个 VLEN） | **未做：等库** | — |
| 非空性见证 | 未做（依赖 QCP 的初始 VC 与 params 布局前提，可在单元之前做，本轮没排上） | — |
| `pkg-*/`、`proof/check.py`、`ledger.json`、门禁六条 | 未做 | — |
| HVX | 不做（监督者已批准） | `PLAN.md` §3 |

## 目标生成记录（target_generation）

- 源：三个 AVX2 kernel 原版逐字节拷贝到 `impl/`（`git -C benchmark/XNNPACK log -1` = `867d5a3447`，`git status` 对这三个目录无改动）：
  - `impl/qu8-vprelu-avx2-u16.c` `0d3b38f2a0269a5e2acd56419074d5c9ead67d066bdea275dc344a670d01cf88`
  - `impl/qu8-vpreluc-avx2-u16.c` `dff5e0c8ab561570995943720a830f8be3a245d80a2474b9f1893f292b6067a9`
  - `impl/qu8-vrpreluc-avx2-u16.c` `e7ecafee14f2b0aaa74284431ecb5714952d58d15e6e0a02044fad359b87dd1f`
- 目标（新写，沿用 w07 qs8 目标与 AVX2 的算法：同样的常数、运算顺序、fp32 clamp 先 max 后 min、magic bias 12582912.0f、`0x4B400000 - zpo`），LMUL：e8m1 → 中间 i32/f32 m4 → 窄化 i16m2 → u8m1。与 w07 的差异：输入 `vzext_vf4`+`vreinterpret`，输出窄化 `vnclip(i32→i16)`→`vmax_vx(0)`→`vreinterpret`→`vnclipu(u16→u8)`，等价于 `packs_epi32`+`packus_epi16`。
  - `target/qu8-vprelu-rvv-u1v.c` `94ef1dc974389f2d366caf4c766a15f3c46282af9bf8be28c91c80ae96d457d6`
  - `target/qu8-vpreluc-rvv-u1v.c` `af4c53315044a82ac3a3f0eefaecb0ca69fd6c01df3348db7c9cf8aadb8ffecd`
  - `target/qu8-vrpreluc-rvv-u1v.c` `d157c1248d67a2eeba7790ee3c8145f7105587d88ee86cfc7d59440dda86f6ce`
- **尝试次数：1**（编译一次通过，差分一次通过，没有失败尝试）。
- 差分测试（`difftest/harness.c`，`dev/build_dt.sh` 编译、`dev/run_dt.sh` 运行；`-O2 -fwrapv -ffp-contract=off`，zig clang 20.1.2；`-fwrapv` 的理由：非法的 int32 zero point 会让 scalar 与 AVX2 的标量 prelude 有符号溢出 UB，我们只比较位语义）。每个 kernel 每个配置 1728 例：模式 0（init 式参数）、1（|zp| ≤ 2^14）、2（任意 int32 zero point、任意 float 乘子含 NaN/Inf/±0/denormal/任意位模式、output_min/max 有 1/3 概率是任意 int32）、3（65536 元素 (a,b) 全网格，24 组参数）、**4（新增：output_min/max 取 ±1000 附近，使 vout 越出 [0,255]，专门验饱和窄化）**；batch 1..200 以及 255…4099；输入尾部越界填充在两次运行里不同（0x00/0xFF、0x7F），输出前后 32 字节哨兵检查。
  - AVX2（本机 gcc）：3 个 kernel × 1728 例，0 失败；`avx2 == scalar_u1 == scalar_u8`（模式 0、1、3，scalar 可比较的部分）三个 kernel 都成立。
  - RVV：qemu-riscv64 7.2 与 11.1.3、VLEN 128/256/512、tail-agnostic 与 `rvv_ta_all_1s/ma_all_1s` 两种，共 12 个配置 × 3 个 kernel：输出日志与 AVX2 日志**逐字节相同**（含各例的 FNV 哈希）。日志 `logs/dt-avx2-<k>.log`、`logs/dt-rvv-<k>-<qemu>-v<vlen>-<off|ta1>.log`。
  - **QEMU 7.2 偶发段错误一次**（`vrpreluc`，VLEN 256，ta off，rc=139）：同配置重跑 3 次均 rc=0 且与 AVX2 逐字节相同（`logs/rerun*.log`），11.1.3 同配置通过；与 COMMON-RULES 里提到的 QEMU 7.2 偶发段错误一致，不是目标的问题。
  - 差分测试有分辨力：把 `vprelu` 目标里的 `vmax_vx_i16m2` 去掉（`dev/mutant.sh`），在 mode 4 下与 AVX2 有 550 行不同（`logs/mut-nomax.log`）。

## 规则工具 lowering

- 工具 `tools/rvv_ptr_lower/rvv_ptr_lower.py`，版本串 `rvv_ptr_lower 1.21.0`，sha256 `431eba80b86ab16821d5ba05bcbd7babbae20226ba84a02fbeccb8677292c37c`；`config.json` sha256 `40a20251…ab69`（完整 `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`）。仓库里该工具当前是未提交的修改状态（`git status` 显示 `M tools/rvv_ptr_lower/rvv_ptr_lower.py`），我钉的是当时工作副本的哈希；进包时需要监督者确认这是批准的 v1.21.0。
- 命令：`python3 tools/rvv_ptr_lower/rvv_ptr_lower.py --isa rvv|x86 --out-dir <dir> <file>`（`dev/lower.sh`）。
  - RVV：`qu8-vprelu` 23 处改写 / `vpreluc` 20 / `vrpreluc` 21，**0 拒绝**；
  - x86：`vprelu` 190 处 / `vpreluc` 170 / `vrpreluc` 170，**0 拒绝**（X-C 出参形式：`qcpo__mm256_*`、`qcp_copy_*`）。
- 没有手改源码、没有自写改写脚本、没有 manual-rewrites。（尚未跑 QCP 单元，所以 do-while 崩溃与否还不知道。）

## Coq：逐 lane 等价与规格（统一库 v1.6.6 的 lane 模型）

- 库：`intrinsics-v1.6.6`，`SHA256SUMS` 的 sha256 `27623ca91efdc62e9db33c2dad5bed71fd4fceab478b3bcbd881ed66da60dc09`；用到的文件（逐字节拷贝到 `dev/lib/`，`dev/build_coq.sh` 用 `cmp` 核对）：`x86/X86Base.v` `5e648f17014fde9f8fca283eca9c9b17c4dd5bb39a1e9742cd1d8fd3fa2f75b2`、`x86/X86Range.v` `5685e7df55cf8f6796f6b5e619911a8bef77066ae6d9639140b2d61384d2ea44`、`x86/X86Lib.v` `aa51889dcfed421c1cee5e51f28e28644b4b4462e83f8ff420b2bc3550b74e5b`、`rvv/RvvModel.v` `67907dbb1f83ecad7affbb26ce76b105c3c435e75b2831f9dcb5dc6928d787ab`、`rvv/RvvNan.v` `ad976696b5097c12238e8a57eb6a8aa1e187b7f44f691a714fe5f1fc6daa3ddb`。本轮没有用到的合同头文件（`x86_contracts.h` `a078f4431a7a01ea80a1ce4a5b2d757d51c21723f9027135930030fb8acdd723`，`rvv_contracts_vlen128/256/512.h` `397a40f6…`/`f2b25c3b…`/`8e21c502…`）待单元阶段写进 ledger。
- 文件（`coq/`，总计 1057 行；`dev/build_coq.sh` 从干净目录编译，rc=0，无 `Admitted`/`Axiom`/`Parameter` 字样）：
  - `FloatComm.v`：binary32 加法、乘法在常量 NaN 选择器下可交换（`bsn_plus_comm`、`bsn_mult_comm`、`plus_comm_gen` 等）；x86 的 `_mm256_add_ps/_mm256_mul_ps` 合同是"两种操作数顺序均可"的关系（`X86Base.ok_add_ps/ok_mul_ps`），需要它；
  - `FloatLane.v`、`ClampRel.v`、`ClampRel2.v`：x86 `max_ps/min_ps`（第二操作数规则）与 RVV `vfmax/vfmin`（maximumNumber）逐 lane 关系；两步 clamp 之后数值相同、仅零的符号可能不同，且都不是 NaN（`clamp_rel`）；
  - `AddMulRel.v`、`AddRel.v`：x86 mul（含 NaN：`quiet`）与 RVV `vfmul` 的 `nan_eqv`；x86 add（两种顺序）与 RVV `vfadd` 对 magic bias 在 ±0 / ±Inf 上**逐位相等**；
  - `PreluLane.v`：整数辅助引理（`blendv_epi8`、`sub/mullo` 与 RVV 的 `rv_sub32/rv_mul32` 相同）、**饱和窄化**：`x86_pack_u8`（`packs_epi32` 后接 `packus_epi16`）与 `rv_pack_u8`（`vnclip`→`vmax 0`→`vnclipu`）都等于 `max 0 (min 255 (s32 v))`（`x86_pack_u8_eq`、`rv_pack_u8_eq`）；
  - `LaneAll.v`：`chain_eq`（公共的 cvt→mul→clamp→magic→减→窄化链）和三个 kernel 的逐 lane 定理 `lane_vprelu`、`lane_vpreluc`、`lane_vrpreluc`：对任意 zero point（int32）、任意 float 乘子位模式（NaN、Inf、±0、denormal 都包含）、任意 `min/max` 的 clamp 位模式（仅要求非 NaN，实际是 int32→float 的结果）、任意字节 a、b，AVX2 的 lane 与 RVV 的 lane 相同；
  - `PreluSpec.v`：三个 kernel 的逐元素函数与列表提升（`prelu_elem`/`preluc_elem`/`rpreluc_elem`，以及 `*_list` 与 `Zlength`/`Znth`/`ext` 引理、元素值域 [0,255]）。规格就是 RVV 的 lane 函数；AVX2 侧通过 `lane_*` 转换；
  - `UCharFacts.v`：`UCharArray` 的字节范围引理（供 bridge 的 QCP 策略用）。
- `Print Assumptions`（`logs/coq-LaneAll.log`）：只有 `ClassicalDedekindReals.sig_not_dec`、`sig_forall_dec`、`FunctionalExtensionality.functional_extensionality_dep`、`Classical_Prop.classic`，都在 STANDARD 白名单里；没有 `addr_of_arrow_field_inv`。
- **一处需要库补的地方：** 我在 `LaneAll.v` 里用自己定义的 `x86_pack_u8` 代表"`_mm_packs_epi32` 接 `_mm_packus_epi16` 的单 lane 语义"。库补上 X2（`x86_mm_packus_epi16`）后，要在包里证明该库函数的 lane 等于 `x86_pack_u8`（这一步是 AVX2 单元里 pack 之后的向量级引理，和 w07 的 `x_pack` 引理同类）；目前没有做。
- 复用：`FloatComm`/`FloatLane`/`ClampRel*`/`AddMulRel`/`AddRel` 的证明思路来自 w07 的 `PreluCore.v` 和库 cross-check（`xcB_quiet_nan`、`xcB_lorge`、`xc_W07_*`），但 w07 的引理是对它自带的 `FloatLib` 函数写的，这里按库的 bit-lane 模型（NaN 位模式、操作数顺序关系）**重新证明**，约 800 行；没有直接沿用 w07 的任何 `Qed`。

## spec / bridge（QCP）

- `dev/gen_spec.py <k> <dir>` 生成 `spec.c`（只含 `equivalent`）、`bridge.c`（两侧 kernel 合同）、`compare.c`（比较器，函数体有证明）；三个 kernel 一份模板。`spec/observation.v`：`outputs_related x y := x = y`（u8 输出逐字节相等）。
- 合同（节选，三个 kernel 同形）：AVX2 侧 `Zlength(A) == batch + 16`（XN_OOB_READS），vprelu 的 `B` 同；vpreluc/vrpreluc 的 `B` 是 1 个字节（`UCharArray::full(input_b, 1, B)`）；RVV 侧 `A`（以及 vprelu 的 `B`）恰好 `batch`；Ensure 是 `UCharArray::full(output, batch, prelu_list(…))` / `preluc_list(zpa, B0 - zpb, …)` / `rpreluc_list(zpa, B0 - zpb, zpo, rpm, …)`。**这些合同文本就是将来证明 kernel 函数体时要用的，不得改动**（check.py 的 `contract_eq` 门禁要逐 token 比较）。
- 策略：`proof-src/c/bridge/ubr.strategies`（w07 的规则 4、6、7、13、14、15、18 从 `CharArray` 改成 `UCharArray`，规则 19、20、22 不需要而去掉），soundness 证明 `proof-src/ubr_strategy_proof.v`（由 `dev/port_strat.py` 从 w07 机械移植，再手改一处 `sizeof_uchar`），`StrategyCheck` 与 coqc 通过（`logs` 未单列，见 `dev/brrun/vprelu/strat.*.log`）。
- 结果（`dev/run_bridge.sh <k>`，从 spec/bridge/compare 重新生成单元，QCP 符号执行 rc=0；`Checked.v` 每个 VC 一条 Lemma，rc=0）：三个 kernel 各 **15 个 VC，全部 Qed**（9 条手证：比较器边界、`batch+16 → batch` 切分与合并；其余统一策略）。`Print Assumptions`：`python3 -I dev/axcheck.py dev/brrun/{vprelu,vpreluc,vrpreluc}/checked.log` 对每个 log 报告 15 条 Print Assumptions，全部在 STANDARD 白名单内，无 `addr_of_arrow_field_inv`（rc=0）。
- B1 扫描（`python3 build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py dev/brrun/{vprelu,vpreluc,vrpreluc}/b/flat_goal.v`）：71 个 VC、590 个 LHS 原子，**0 个 VC 在同一地址出现两次**。（kernel 单元还没有，扫描要在单元之后重做。）
- 手证来源：`proof-src/vprelu/hand.v` 由 w07 的 `hand.v` 机械移植（`dev/port_bridge.py`）并删去 `Z.rem_1_r` 行；`vpreluc`、`vrpreluc` 的 `hand.v` 由 `dev/mk_c_hand.py` 从 vprelu 的派生（去掉 B 数组的切分，换成单字节），并在 `partial_solve_wit_3` 补一句 `prop_apply (uchar_full_range input_b_pre 1 B)`。

## 条件登记

| 编号 | 类别 | 内容 | 依据 | 来源类别 |
|---|---|---|---|---|
| `[VEKTO-C-010]`（qu8 实例） | C | `mn-zpo`、`mx-zpo`、`1262485504-zpo` 在 int32 内；vpreluc/vrpreluc 另加 `Znth(0,B,0) - zpb` 在 int32 内 | 标量 prelude 的有符号溢出是 C UB（AVX2 源与 scalar 都有）；`src/tensor.c:72-75` `check_zero_point` 限制 quint8 zero point ∈ [0,255]；`microparams-init.c:1027-1049` 固定 `output_min=0`、`output_max=255` | C 未定义行为 + XNNPACK 运行时强制 |
| `[VEKTO-M-001]` | M | AVX2 kernel 读 `input_a`（vprelu 另含 `input_b`）后 15 字节：建模为可读 `batch+16`；RVV 只读 `batch` | `XNN_OOB_READS` / `XNN_EXTRA_BYTES`（`include/xnnpack.h`，同 CONDITIONS 的 C-011 类） | XNNPACK API 约定 |
| `[VEKTO-C-018]` | 建模限制 | 输入输出缓冲区不重叠，不覆盖原地调用 | 用户 11-09 裁定 | 我们自己的选择 |
| G（params 联合体布局，只用于非空性见证） | G | 沿用 w07：字段 k 在 `params_pre+4k` | w07 `ledger.json` | 我们自己的选择（仅见证），**尚未写** |

- C-010 在 vpreluc/vrpreluc 里多一条（slope 的 int32 差）：AVX2 与目标都在循环外算 `(int32_t) *input_b - slope_zero_point`，`zpb` 取极负值时有符号溢出；quint8 的 `zpb ∈ [0,255]` 使它恒成立。
- **没有 C-017/C-017b**：乘子可为 NaN/Inf/±0/denormal，`vfpacc` 可为 NaN（0×Inf），但两侧 clamp 在 magic bias 之前都去掉了 NaN，输出是 u8 字节（`lane_*` 定理覆盖，差分模式 2 也覆盖）。
- **原版不等价结论：无**（三个 kernel 差分一致、lane 定理成立）。

## 需要监督者处理 / 提醒

1. **库缺 9 个 intrinsic：** `REQUEST-INTRINSIC.md`（R1–R7、X1、X2）。其中 RVV 的 7 个在库里已有 Coq 模型函数，只缺头文件合同和 difftest（文件里列了行号）；x86 的 2 个需要新写 lane 函数（X1 = `cvtepi8_epi32` 去符号、X2 = `packs_epi16` 换饱和区间）。
2. 规则工具 v1.21.0 在仓库里处于"未提交修改"状态（`git status` 的 `M tools/rvv_ptr_lower/*`）。我用的工作副本哈希见上；进包前请确认这就是批准版本。
3. C-010 增补的"slope 的 int32 差"一条是 qu8 的 vpreluc/vrpreluc 才有（见上），请审。
4. x86 库的 `_mm256_mul_ps/_mm256_add_ps` 合同是关系（`exists R, R_mm256_mul_ps(…)`），AVX2 单元的 VC 证明要处理这个存在量词；我的 `LaneAll.v` 已按 `ok_mul_ps/ok_add_ps` 写成对任意满足该关系的结果成立，单元阶段直接用。
5. 沙箱提示：包含 `/\` 加空格、`#include` 行、某些 heredoc 结尾的命令会被 Bash 工具拒绝，所以 Coq 与 `.strategies` 文件我都用 Write 工具写。

## 发现的问题 / 重试

- 无 QCP 缺陷新发现。bridge 单元用到的 QCP 行为（策略拆分 `batch+16 → batch`）与 w07 一致。
- 重试记录：目标 1 次生成；差分 1 次通过（QEMU 7.2 偶发段错误 1 次，重跑通过）；bridge：`ubr_strategy_proof.v` 第一版因 `sizeof(UCHAR)` 与 `sublist_sublist_gen`（w07 在 `AvxChar.v` 里）两处失败，修复后通过；`hand.v` 移植后在 `Z.rem_1_r`（规则 19 产物，已去掉）、vpreluc 的 `return_wit_1`（B 切分）、`partial_solve_wit_3`（`uint8_list B`）、vrpreluc 的 `rpm`（不是 `pm`）四处失败，逐个修复后三个 bridge 全部通过。Coq 的 lane 引理开发中有若干编译错误迭代（`Prec_gt_0` 实例、`lia` 对 `mod` 的选择、`f_equal` 提前关闭目标等），均已修复，不影响结论。

## 下一步（库补齐后）

1. 把 R1–R7、X1、X2 补进库后，写 AVX2 与 RVV 的 QCP 单元（RVV：`proof/units/rvv/kernel.c.in` 式的只加注释的单元，三个 VLEN；AVX2：循环不变式 + cut 事实，参考 w07 `gen_avx_unit.py`），先用小单元（900 s 内）摸规模再上整核（`timeout` ≤ 7200 s，96 GiB）。
2. 在 AVX2 单元的向量级引理里把库函数 `x86_mm_packus_epi16`、`x86_mm256_cvtepu8_epi32` 与 `LaneAll.v` 里的 `x86_pack_u8`、字节零扩展对上；使用 `lane_vprelu/lane_vpreluc/lane_vrpreluc`。
3. 按监督者批准的方案组装 `pkg-vprelu/`、`pkg-vpreluc/`、`pkg-vrpreluc/`（由同一模板脚本生成，共用文件字节相同并校验哈希）；`proof/check.py` 参照 `w22-e3-f32qs8cvt/work/pkg-v3` 的门禁（合同逐 token 相等加变异检查、difftest 重跑、调用闭包、`status.json`、witness、B1 扫描），**不沿用 w07 的自带合同**。
4. 非空性见证（`witness_stmt.py` 路线）可以不等库先做。
5. 整包门禁每个包预计超过 2 小时，到时把命令写进 REPORT 交监督者跑。

## 复现命令（均在 `work/` 下，开发用脚本，不属于最终包）

- 目标差分：`bash dev/build_dt.sh && bash dev/run_dt.sh`（输出见上；`run_dt.sh` 约 15–25 分钟）；
- lowering：`bash dev/lower.sh`（rc=0，6 个 OK）；
- Coq：`bash dev/build_coq.sh`（从干净目录编译库模型与 `coq/*.v`，末行 `no Admitted/Axiom/Parameter word in coq/*.v`）；
- bridge：`bash dev/run_bridge.sh vprelu|vpreluc|vrpreluc`（每个约 3–6 分钟；`coqc Checked rc=0`）；
- B1：见上。

## 文件清单

`PLAN.md`、`REQUEST-INTRINSIC.md`、`REPORT.md`；`impl/`（3 个原版）、`target/`（3 个冻结目标）、`spec/observation.v`；`coq/`（lane 与规格理论）；`proof-src/`（bridge 的策略、策略证明、`header.v`/`hand.v`）；`difftest/harness.c`；`dev/`（开发脚本、库模型拷贝与 .vo、lowering 输出、bridge 运行目录）；`logs/`。

---

# 第二阶段第 2 轮（库 v1.7.0 / 规则工具 v1.22.0 重基；进行中，随完成项更新）

## 已完成
- **重基到库 v1.7.0**（`SHA256SUMS` sha256 `bcf4224741e6dafa07de15404c9e0ff1435b29e5036a2ff66e0043d5b5a260c7`）：`dev/lib/{x86,rvv}` 换成 v1.7.0 的 `X86Base/X86Range/X86Lib/RvvModel/RvvNan/RvvArray`；`dev/build_coq.sh`（从干净目录重编库模型与 `coq/*.v`）rc=0，`LaneAll.v` 的三个 lane 定理在 v1.7.0 模型上仍成立，`Print Assumptions` 仍只有 4 条白名单公理。R1–R7、X1、X2 都已交付（`qcp_p_vzext_vf4_u32m4` 等；x86 `x86_mm_packus_epi16` 的定义是 `sat_u8 (s16 …)`，`x86_mm256_cvtepu8_epi32` 是 `byte`）。
- **规则工具 v1.22.0**（`rvv_ptr_lower.py` sha256 `90b6d7eceb7287a1cc12413489b0106f5569cb4a0c8465ba80115fa6dd2af510`）：`dev/lower.sh` 重跑，6 个单元 0 拒绝；kernel 的 lowered 文本与 v1.21.0 逐字相同（只有头文件和 json 的版本串不同）。QCP 在 RVV 的 do-while 附近没有崩溃，所以没有用 R58。
- **输出缓冲区改为 `undef_full`**（spec、bridge、kernel 合同一致）：库的 store 合同吃 `UCharArray::undef_full(p, n)`，这比"任意初始内容"的 `full` 更一般；RVV 合同加了 `(vf : Z -> Z)` 与 `vsl_ok(VLEN/8, vf)`（库 `vsetvl` 合同的前提，非确定三段模型），所以 bridge 与 RVV 单元按 VLEN 各一份（`@N@` 占位符，由 `dev/gen_spec.py` 生成）。三个 kernel 的 bridge（VLEN 256）重新证明：各 15 个 VC，全 Qed，`dev/axcheck.py` 白名单内。
- **RVV 单元（vprelu，VLEN 256）QCP 符号执行 rc=0，297 s，151 个 VC。** 单元 = 库头文件逐字 + 上下文 + lowered kernel（只加注释：合同、循环不变式、`where`），`dev/gen_rvv_unit.py` 生成并检查去注释后 token 与工具输出相同。需要的策略（`proof-src/c/rvv/rvv.strategies`，每条的可靠性证明 `proof-src/rvv_strategy_proof.v.in` 都编译通过）：UChar full 合并/相等（沿用 w07 的规则 4、6、7、13、14、18，改为 `UCharArray`）、`UIntArray`/`UShortArray` 的 `full ⊢ undef_full`（拷贝目标）、`UCharArray::undef_full` 的拆分与相等；其中与 `?q` 配对的规则会让 QCP 的表达式数爆炸（"rule 21 … expressions 57683"），拆分规则必须用共享 `?p` 模式，仅"undef 相等"规则（规则 22，原子很少）用 `infer(q == p)`。`mod1.strategies`（`x % 1 == 0`，来自 `assert(batch % sizeof(uint8_t) == 0)`）沿用 w07。
- 策略 / 模型 / `flat_goal.v` 的 Coq 编译全部 rc=0（`dev/run_rvv.sh vprelu 256 coq`）。

## 进行中 / 未完成
- **151 个 RVV VC 的证明**：`dev/check_rvv.sh vprelu 256 explore` 在跑（每个 VC 用统一策略，列出剩下的目标）；`entail_wit_1/2`、`return_wit_1` 需要手证（chunk 引理：库的 list 合同嵌套项的逐 lane 公式 = `prelu_elem`）。
- 其余：vpreluc / vrpreluc 的 RVV 单元，VLEN 128/512；AVX2 单元（整核 QCP，用库的 `qcpo_*` 合同与关系式 `R_mm256_mul_ps/R_mm256_add_ps`；cut 事实的写法参考 w07 的 `gen_avx_unit.py`）；见证；`pkg-*/` 与 `check.py`；整包门禁。
- 开发期注意：QCP 单个 RVV 单元约 5 分钟；后台任务在每次工具调用里最长 10 分钟，更长的命令要用 `run_in_background` 并设足 `timeout`；配额停止会杀掉后台任务，恢复后需要重跑。

## 第 2 轮进展（续）：RVV vprelu @ VLEN 256 已全部证完
- `dev/gate_rvv.sh vprelu 256`：151 个 VC（QCP 符号执行 82 s）全部证明，32 个 Part 并行 + `Checked.v` 对 `flat_goal.VC_Correct` 做模块 ascription，rc=0，155 s；`dev/axcheck.py` 对 151 份 `Print Assumptions` 报告：全部在 STANDARD 白名单内、无 `addr_of_arrow_field_inv`。其中 3 个手证（`proof-src/vprelu/rvv_hand.v`：`entail_wit_1/2`、`return_wit_1`），148 个由统一策略证明。
- 手证用的新引理（`coq/`，`dev/build_coq.sh` 从干净目录编译 rc=0，无 Admitted/Axiom/Parameter 字样）：`RvvChunk.v`（库合同的嵌套 `app (rv_..._list …) T` 项逐 lane 化简，`vprelu_chunk` / `vprelu_chunk_off`：一次循环迭代写出的 chunk = `prelu_list` 对 `sublist k (k+n)`）、`VcFacts.v`（`prelu_list_app`、`prelu_list_sublist_split`、`fp32_eq_refl`）、`MagicConst.v`（浮点字面量 12582912.0 的位模式 0x4B400000，证明沿用 w07 的 `magic_real`）。
- **循环不变式里 float 局部量必须写成位相等：** `x == y`（float）会被 QCP 当成 `fp32_eq`（IEEE 相等），NaN 乘子下不自反、±0 下位模式不同，既证不了入口又推不出 lane 的位相等。不变式一律写 `bits32(x) == bits32(y)`、`bits32(magic_bias) == 1262485504`；chunk 引理的假设也据此是 `bits32 pmv = bits32 pm`。
- 策略（`proof-src/c/rvv/rvv.strategies`）去掉了为所有 `UCharArray` 加 `uint8_list` 的规则 18（它对每个寄存器数组都触发，让 QCP 变慢 4 倍并产生不可证的 `uint8_list(含任意尾部的列表)` 目标）；字节范围只在手证里用 `uchar_full_range` 从 A、B 取。
- 开发工具：`dev/run_rvv.sh`、`dev/gate_rvv.sh`、`dev/pipeline_rvv.sh`（QCP→coq→并行证明）、`dev/par_explore.sh`（探索统一策略剩余的目标）。
- 正在做：vprelu 的 VLEN 128/512（同一手证，理论上不变）；之后 vpreluc / vrpreluc 的 RVV 单元（标量 slope，需要各自的 chunk 引理与不变式），再是 AVX2 单元。

## 第 2 轮进展（再续）：RVV 九个单元与 AVX2 三个单元（记录于 11-15）
- **RVV 九个单元全部证完**（vprelu 151 VC；vpreluc 138；vrpreluc 142；VLEN 128/256/512 各一份）：QCP 符号执行 + 32 个 Part 并行 + `Checked.v` 对 `VC_Correct` 模块 ascription，rc=0；`dev/axcheck.py` 全在白名单内。vpreluc/vrpreluc 的 `input_b` 建模为 `store(input_b, unsigned char, b0)` 且 `0 <= b0 <= 255`（QCP 不能从 `UCharArray::full(p,1,..)` 读 `*p`）；spec、bridge、手证、不变式随之重生成；九个 bridge（3 kernel × 3 VLEN）各 15 个 VC 全 Qed。日志：`logs/pipe-*-*.out`、`logs/all-rvv-c.out`。
- **AVX2 三个单元 QCP 符号执行 rc=0**（vprelu 118 s / 510 VC；vpreluc 115 s / 468 VC；vrpreluc 109 s）。单元 = 库 x86 头文件逐字（`VEKTO_X86_BYTES_UCHAR`）+ 上下文 + lowered kernel（只加注释：合同、两个 `for` 前的不变式、每个 `loadu` 的 `where`、尾部起点的 Assert）。三个关键点：
  1. 尾部写 `*output = (uint8_t)…` 需要 `batch - 4 - 2 >= 1`，QCP 不会从 `batch & 4` 之类推出；在 `assert(batch <= 7 * …)` 之后加一个 `Assert`，状态同不变式，另加 `0 < batch <= 7 && (batch == v && (batch & 4) == … )` 的 7 路析取（`dev/gen_avx_unit.py` 的 `TAIL_ASSERT`）。QCP 把它展开成 7 个 VC，由统一策略与手证选择分支（`entail_wit_5`）。
  2. 策略 `proof-src/c/avx/avx.strategies`：在 RVV 策略基础上加规则 23（`undef_full` 的首字节被写：右侧用 `undef_data_at`，不是 `store`）、25（`undef_full(p,0)` 擦除）、26/27（`pointer_offset` 嵌套归一化，沿用 w20 的形式）。每条的可靠性证明在 `proof-src/avx_strategy_proof.v.in`，编译 rc=0。曾试过 `store(…) ⊢ full(p,1,[v])` 的规则（原规则 24）：它会把 vpreluc 的 `store(input_b, …)` 也转成 1 元素数组，使 `*input_b` 不可读，已删除；改为手证里用 `store_uchar_full` / `poly_store_uchar_full` 转换。
  3. vpreluc/vrpreluc 的循环不变式里要写 `slope == b0 - zpb`（局部 int 变量），否则函数末尾 "Fail to Remove Memory Permission of slope"。
- **AVX2 三个单元的全部 VC 已证明**（`dev/gate_avx.sh`：32 个 Part 并行 + `Checked.v` rc=0 + `Print Assumptions` 全在白名单内、无 `addr_of_arrow_field_inv`）：vprelu 510 VC（13 个手证）、vpreluc 468 VC（13 个手证）；vrpreluc 见下（进行中则以日志为准）。手证由 `dev/gen_avx_hand.py` 生成：循环 `entail_wit_1…5`、尾部 `return_wit_1…7`（batch = 7,3,5,1,6,2,4）、`return_wit_8`。
- 新增 Coq 引理（`dev/build_coq.sh` 顺序：… `RvvChunk X86Chunk X86Prelu X86PreluC X86Tail`，编译 rc=0，无 Admitted/Axiom/Parameter）：`X86Chunk.v`（`cvtepu8`、`packs`、`packus`、存 8 字节的逐 lane 公式）、`X86Prelu.v`（`x86_chunk_vprelu_n`：由 `R_mm256_mul_ps/R_mm256_add_ps` 与 `LaneAll.lane_vprelu` 得到"一次 8 lane 的 pack 结果的前 n 个字节 = `prelu_list` 的 `sublist`"；`prelu_cat`）、`X86PreluC.v`（vpreluc/vrpreluc 同理，`preluc_cat/rpreluc_cat`）、`X86Tail.v`（尾部 4/2/1 字节的部分存储 = `x86_store_bytes_u P 8` 的 sublist；`srli_epi64 P 32` 等的 lane 公式；`sub_merge2(r)`、`close_out`、`store_uchar_full`、`set1_magic`）。

## 第 2 轮进展（再续 2）：三个包与 check.py（11-15，配额停止后重启最终检查）
- **三个包已组装**：`pkg-vprelu/`、`pkg-vpreluc/`、`pkg-vrpreluc/`（`dev/assemble_pkg.py <kernel> <dir>` 生成，各 80 个文件、约 1.2 MB）。内容：`impl/`（与 XNNPACK `867d5a34` 的 `src/qu8-*/gen/` 文件逐字节相同，check.py 校验）、`target/`（冻结的 RVV 目标）、`spec.c`（`equivalent`；VLEN 占位符 `@N@`，check.py 按 128/256/512 实例化）、`spec/observation.v`、`dev/br/<k>/{bridge.c,compare.c}`（两侧合同、比较器）、`dev/lowered/`（规则工具输出）、`coq/`（lane / chunk / spec 理论）、`dev/lib/`（库 v1.7.0 的 `.v`，逐字节拷贝，外部库路径与 SHA256SUMS 记入 ledger）、`proof-src/`（策略、策略可靠性证明、手证、头文件模板）、`tool/rvv_ptr_lower/`（v1.22.0，sha256 钉在 ledger）、`difftest/harness.c`、`proof/check.py`、`proof/allowlist.txt`、`ledger.json`。
- **`proof/check.py`**（唯一最终入口；`--run-dir` 必须为空或不存在，包内不写；无 `--update*`；`status.json` 记完整命令行）：`identity`（包内所有文件 sha256、库文件 sha256、impl 与 XNNPACK 原文件逐字节相同）→ `lowering`（包内规则工具重跑 impl/target，输出与 `dev/lowered` 逐字节相同）→ `coq_core`（库模型与理论从干净目录编译，禁用字样检查，14 个关键定理的 `Print Assumptions` 对白名单）→ `difftest`（原版 AVX2 vs scalar u1/u8 vs RVV 目标：QEMU 7.2 与 11.1.3 × VLEN 128/256/512 × tail-agnostic 开/关，1728 个用例，逐字节相同）→ `bridge`（三个 VLEN：QCP 证 `equivalent` + 比较器，Checked 模块 ascription，`Print Assumptions`）→ `witness`（三个 VLEN：非空性，见下）→ `rvv_vc`（三个 VLEN）→ `avx2_vc` → `closure`（lowered kernel 的每个被调函数都是库合同里的 intrinsic，工具 wrapper 的函数体机械检查为纯转发）→ `contract_eq`（两个 kernel 的证明合同与 bridge.c 的合同逐 token 相等，只做空白归一化，带函数名和签名；spec.c 的 `equivalent` 与被证 bridge 单元相同；被证的 AVX2 程序去注释后与工具输出相同）。为使签名相等，bridge.c 里 AVX2 原型带 `restrict` 与 `XNN_OOB_READS`，与原版一致。
- **非空性见证**（`dev/gen_witness.py`）：从 QCP 为 `equivalent` 生成的初始 VC 读出 Require（15 个纯条件 + 字节数组 / 标量 store + 8 个 params 字段），构造全 0 的具体内存并用 `sepcon_rng` 逐个分配地址区间证明；`vsl_ok N vf` 取 `vf a = min a N`。`G`（params 布局 `params_pre + 4k`）只用于见证。
- **B1 扫描**（`w18-qcp-byvalue-audit/work/tools/scan_goal.py`，对 30 份 goal 文件：9 个 RVV 单元、3 个 AVX2 单元、9 个 bridge、9 个 bridge 策略）：`TOTAL: 3099 VCs, 38515 LHS atoms examined, 0 VCs with duplicate-address LHS in 30 files`。本包没有按值结构体被调函数（AVX2 一侧是 X-C 出参形式）。该扫描未写进 check.py（用外部脚本），列为下一步。

## 最终复跑（干净的顺序运行，2026-11-15）
- `pkg-vprelu`: 2026-11-15 16:48:03 -> 2026-11-15 17:22:32, passed=True; seconds: identity 0s, lowering 25s, coq_core 97s, difftest 5s, bridge 308s, witness 17s, rvv_vc 1077s, avx2_vc 536s, closure 0s, contract_eq 0s; VCs RVV(128/256/512) [151, 151, 151], AVX2 510. Command: `/usr/bin/python3 /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w39-e2-qu8vprelu/work/pkg-vprelu/proof/check.py --run-dir /tmp/vk-w39-e2-qu8vprelu/claude-2069/final-vprelu --jobs 32`
- `pkg-vpreluc`: 2026-11-15 15:46:49 -> 2026-11-15 16:18:27, passed=True; seconds: identity 0s, lowering 28s, coq_core 102s, difftest 10s, bridge 268s, witness 17s, rvv_vc 942s, avx2_vc 526s, closure 0s, contract_eq 0s; VCs RVV(128/256/512) [138, 138, 138], AVX2 468. Command: `/usr/bin/python3 /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w39-e2-qu8vprelu/work/pkg-vpreluc/proof/check.py --run-dir /tmp/vk-w39-e2-qu8vprelu/claude-2069/final-vpreluc --jobs 32`
- `pkg-vrpreluc`: 2026-11-15 16:18:27 -> 2026-11-15 16:47:32, passed=True; seconds: identity 0s, lowering 24s, coq_core 91s, difftest 5s, bridge 270s, witness 17s, rvv_vc 814s, avx2_vc 520s, closure 0s, contract_eq 0s; VCs RVV(128/256/512) [142, 142, 142], AVX2 468. Command: `/usr/bin/python3 /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w39-e2-qu8vprelu/work/pkg-vrpreluc/proof/check.py --run-dir /tmp/vk-w39-e2-qu8vprelu/claude-2069/final-vrpreluc --jobs 32`
- 运行目录在 `/tmp/vk-w39-e2-qu8vprelu/claude-2069/final-<k>/`（`status.json`、`logs/`）。后台进程已全部结束。
- 下一步（若监督者要求）：把库 `gate/` 与 B1 扫描接进 check.py。

## 人工注释清单（监督者 11-15 裁定 3；供对照代码审阅）
注释只加在工具输出（lowered kernel）上，C 的 token 与工具输出相同（`contract_eq` 校验，AVX2 与 RVV 单元均如此）。单元由生成器在 check 时从库头文件 + 工具输出 + 下列文本生成；行号给出"生成器源码行（包内 `dev/`）"和"生成单元内的行（以 vpreluc 为例，库头文件占前面的行，vprelu / vrpreluc 相差个位数行）"。

**合同（Require/Ensure；`dev/gen_spec.py`，输出 `dev/br/<k>/{spec.c,bridge.c,compare.c}`）**
- `gen_spec.py:117-130` `spec.c::equivalent` 的 Require/Ensure：输入域（0<batch<=INT64_MAX、数组可读 batch+16 字节 [VEKTO-M-001]、两个输出缓冲区互不重叠 [VEKTO-C-018]、`mn-zpo`、`mx-zpo`、`1262485504-zpo` 在 int32 内 [VEKTO-C-010]、`vsl_ok(N,vf)`）；Ensure：两个输出由 `outputs_related`（逐字节相等）相关，输入与 params 保持。
- `gen_spec.py:160-182` `bridge.c` 里 AVX2 与 RVV 两个 kernel 的合同：输出 = `prelu_list` / `preluc_list` / `rpreluc_list`（PreluSpec.v）；AVX2 的数组读 batch+16 字节，RVV 读 batch 字节。
- `gen_spec.py:186-198` `compare.c` 的合同与循环不变式（行 `compare.c:8`）：`x[i]==y[i]` 对 i 之前全部成立，从而返回 1。

**RVV 单元（`dev/gen_rvv_unit.py`；每个 VLEN 一份；生成单元内 `unit1.c`）**
- `gen_rvv_unit.py:49` → 单元 2465 行起 `/*@ Inv exists k, ... */`（do-while 之前）：k = batch@pre - batch 且 0<=k<=batch@pre；`input_a/input_b == @pre + k`（vpreluc / vrpreluc：`input_b == input_b@pre`，`slope == b0 - zpb`）；float 局部量以 `bits32(x) == bits32(y)` 写（不用 float `==`，避免 NaN / ±0 问题）；已写出的前 k 个输出字节 = `prelu_list(sublist(0,k,A),…)`，其余 batch 字节是 `undef_full`；输入数组与 params 的 store 原样保持。
- `gen_rvv_unit.py:60` 单元 2406 行 `/*@ where vf = vf */`：把库 `vsetvl` 合同里的非确定函数 vf 绑定到合同变量。
- `gen_rvv_unit.py:61-62` 单元 2409 行 `/*@ where b = input_a@pre, n = batch@pre, L = A */`（及 B）：向量加载合同的基址、窗口长度、列表实参。

**AVX2 单元（`dev/gen_avx_unit.py`；单元 `dev/au/<k>/unit1.c`）**
- `gen_avx_unit.py:60-62` → 单元 994 行（16 字节主循环前）与 1111 行（8 字节循环前）的 `/*@ Inv exists k, ... */`：与 RVV 不变式同构；另有 8 个常量寄存器的 `UIntArray::full(<局部>.s, 8, x86_...)`（`set1` 的 lane 值，magic bias 为 `set1_epi32(1262485504)`）；已写前 k 字节 = `*_list(...)`，其余 `undef_full(output, batch)`。
- `gen_avx_unit.py:65-67,79` → 单元 1180 行 `/*@ Assert exists k, ... */`（尾部起点，紧接 `assert(batch <= 7*…)`）：状态同不变式，另加 `0<batch<=7 && ((batch==v && (batch&4)==… && (batch&2)==… && (batch&1)==…) || …)` 七路析取。意图：QCP 不会从 `batch&4` 等推出 `batch-4-2>=1`（尾部最后一个标量写需要）；析取使 QCP 展开成七个 VC，由手证与统一策略选分支。
- `gen_avx_unit.py:80-90` → 单元 1014、1019、1131、1200 行 `/*@ where b = input_a@pre, i = …, n = batch@pre + 16, T = A */`（B 同理）：`_mm_loadu_si64/128` 合同的基址、偏移、窗口长度、列表。
- 策略与可靠性证明：`proof-src/c/{rvv,avx,bridge}/*.strategies`、`proof-src/*strategy_proof.v*`（每条规则一个证明）。手写的 Coq 证明：`proof-src/<k>/{rvv_hand.v,avx_hand.v,hand.v,header.v}`，AVX2 的由 `dev/gen_avx_hand.py` 生成。

## 最终复跑（监督者 11-15 裁定后；每包一次原位、一次拷贝到另一目录；顺序、无重叠）
- `pkg-vprelu`, in-place: 2026-11-15 20:21:49 -> 2026-11-15 20:57:06, passed=True; stages identity 0s, lowering 23s, intrinsic_difftest 201s, coq_core 95s, difftest 105s, bridge 301s, witness 18s, rvv_vc 906s, avx2_vc 465s, b1_scan 0s, closure 0s, contract_eq 0s; intrinsic_difftest: x86 23 register ops + 5 memory ops (13000 cases), RVV 21 ops, 373 model files; b1_scan: 1066 VCs, 12763 atoms, 0 duplicates in 7 files, negative control detected=True. Command: `/usr/bin/python3 /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w39-e2-qu8vprelu/work/pkg-vprelu/proof/check.py --run-dir /tmp/vk-w39-e2-qu8vprelu/claude-2069/final-vprelu --jobs 32`
- `pkg-vprelu`, copy in another directory: 2026-11-15 20:57:06 -> 2026-11-15 21:37:24, passed=True; stages identity 0s, lowering 24s, intrinsic_difftest 388s, coq_core 98s, difftest 216s, bridge 306s, witness 16s, rvv_vc 901s, avx2_vc 465s, b1_scan 0s, closure 0s, contract_eq 0s; intrinsic_difftest: x86 23 register ops + 5 memory ops (13000 cases), RVV 21 ops, 373 model files; b1_scan: 1066 VCs, 12763 atoms, 0 duplicates in 7 files, negative control detected=True. Command: `/usr/bin/python3 /tmp/vk-w39-e2-qu8vprelu/claude-2069/moved-vprelu/pkg-vprelu/proof/check.py --run-dir /tmp/vk-w39-e2-qu8vprelu/claude-2069/moved-run-vprelu --jobs 32`
- `pkg-vpreluc`, in-place: 2026-11-15 21:37:24 -> 2026-11-15 22:09:46, passed=True; stages identity 0s, lowering 24s, intrinsic_difftest 182s, coq_core 99s, difftest 5s, bridge 255s, witness 16s, rvv_vc 865s, avx2_vc 490s, b1_scan 0s, closure 0s, contract_eq 0s; intrinsic_difftest: x86 23 register ops + 5 memory ops (13000 cases), RVV 21 ops, 373 model files; b1_scan: 979 VCs, 12774 atoms, 0 duplicates in 7 files, negative control detected=True. Command: `/usr/bin/python3 /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w39-e2-qu8vprelu/work/pkg-vpreluc/proof/check.py --run-dir /tmp/vk-w39-e2-qu8vprelu/claude-2069/final-vpreluc --jobs 32`
- `pkg-vpreluc`, copy in another directory: 2026-11-15 22:29:24 -> 2026-11-15 23:01:58, passed=True; stages identity 0s, lowering 23s, intrinsic_difftest 184s, coq_core 99s, difftest 5s, bridge 251s, witness 18s, rvv_vc 866s, avx2_vc 504s, b1_scan 0s, closure 0s, contract_eq 0s; intrinsic_difftest: x86 23 register ops + 5 memory ops (13000 cases), RVV 21 ops, 373 model files; b1_scan: 979 VCs, 12774 atoms, 0 duplicates in 7 files, negative control detected=True. Command: `/usr/bin/python3 /tmp/vk-w39-e2-qu8vprelu/claude-2069/moved-vpreluc/pkg-vpreluc/proof/check.py --run-dir /tmp/vk-w39-e2-qu8vprelu/claude-2069/moved-run-vpreluc --jobs 32`
- `pkg-vrpreluc`, in-place: 2026-11-15 23:01:59 -> 2026-11-15 23:34:00, passed=True; stages identity 0s, lowering 23s, intrinsic_difftest 222s, coq_core 89s, difftest 13s, bridge 247s, witness 16s, rvv_vc 830s, avx2_vc 477s, b1_scan 0s, closure 0s, contract_eq 0s; intrinsic_difftest: x86 23 register ops + 5 memory ops (13000 cases), RVV 22 ops, 390 model files; b1_scan: 991 VCs, 12978 atoms, 0 duplicates in 7 files, negative control detected=True. Command: `/usr/bin/python3 /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w39-e2-qu8vprelu/work/pkg-vrpreluc/proof/check.py --run-dir /tmp/vk-w39-e2-qu8vprelu/claude-2069/final-vrpreluc --jobs 32`
- `pkg-vrpreluc`, copy in another directory: 2026-11-15 23:34:00 -> 2026-11-16 00:06:49, passed=True; stages identity 0s, lowering 24s, intrinsic_difftest 184s, coq_core 99s, difftest 6s, bridge 260s, witness 17s, rvv_vc 877s, avx2_vc 496s, b1_scan 0s, closure 0s, contract_eq 0s; intrinsic_difftest: x86 23 register ops + 5 memory ops (13000 cases), RVV 22 ops, 390 model files; b1_scan: 991 VCs, 12978 atoms, 0 duplicates in 7 files, negative control detected=True. Command: `/usr/bin/python3 /tmp/vk-w39-e2-qu8vprelu/claude-2069/moved-vrpreluc/pkg-vrpreluc/proof/check.py --run-dir /tmp/vk-w39-e2-qu8vprelu/claude-2069/moved-run-vrpreluc --jobs 32`
- 新门禁：`intrinsic_difftest`（`difftest/check_intrinsics.py`：库的 `x86/difftest/gen.py` / `gen_mem.py` 与 `rvv/difftest/gen_difftest.py`、`gen_coq.py` 原样使用，只把调用到的 intrinsic 作为过滤集；x86 对真指令（gcc、clang × -O0/-O2/-O3），内存类操作含 guard page；RVV 对 QEMU 7.2 / 11.1.3 × VLEN 128/256/512 × tail-agnostic 开/关；每个 Coq 数据文件 vm_compute 证明库函数与全部观测一致；x86 一个、RVV 每个 VLEN×op 一个观测被篡改的负例必须失败。命令记在 `status.json` 的 `stages.intrinsic_difftest.command` 与 `<run>/intrinsic-difftest/status.json`；库侧被钉的文件与 sha256 在 ledger `library.files`）和 `b1_scan`（`tool/scan_goal.py` 为 w18 的脚本逐字节拷贝，对本次运行的 7 份 flat_goal 扫描，另有合成的重复地址 goal 作负例，必须报出）。
- 说明：(a) `qcp_p_vreinterpret_*` 三个 intrinsic 在库的观测里没有可篡改的输出，无负例（记在 `no_negative_control`）；(b) RVV 生成器的 `inventory.json` 路径不在发布包里，检查脚本把该行替换为发布包的 `rvv_ops.json`（与已批准的 E1 c08 同法），其余生成器源码原样 exec；(c) 规则工具钉在批准的 v1.22.0（`dev/tool-v1.22.0`，sha256 `90b6d7ec…`）；仓库里的工具此后已升到 1.23.0，kernel 文本相同，头文件与 json 的版本串不同，所以包里不用它；工具靠 `RVV_PTR_LOWER_REPO`（工具文档中的仓库根覆盖）在拷贝目录下找到 clang 与 XNNPACK；(d) 第一次拷贝目录运行因缺这个环境变量失败，已修；(e) 后台作业上限 2 小时，wrapper 被截断两次后按"已通过的步骤不重跑"的标记续跑（`logs/done-*`），续跑只跳过对当前包内容已通过的步骤。
