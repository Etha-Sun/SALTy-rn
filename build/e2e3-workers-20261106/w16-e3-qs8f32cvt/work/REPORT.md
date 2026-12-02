# W16 报告：E3-25 qs8-f32-vcvt（NEON u32 ↔ AVX2 u16）

## 结论

**完成（有条件）：** 在 C-007（`zero_point ∈ [-128,127]`）加三条候选条件（W16-local-1/2/3）下，A=`xnn_qs8_f32_vcvt_ukernel__neon_u32` 与 B=`xnn_qs8_f32_vcvt_ukernel__avx2_u16` 两个**原版**整核等价（`spec.c::equivalent`，观察关系"数值相等或两边都是 NaN"），`proof/check.py` 从空目录跑通，rc=0。**无条件的原始结论是 A ≢ B（保留）：** `zero_point` 超出 [-32640, 32640] 时输出不同。

## 最终命令与结果
- 命令：`python3 proof/check.py --jobs 32 --run-dir dev/final4`（运行前目录为空，`dev/run_chk.sh final4` 先 `rm -rf` 再 `mkdir`；外层 `timeout 21600`）。
- **rc=0**，日志 `logs/final4.out`（副本 `evidence/check-final4.out`），状态 `evidence/check-final4-status.json`。
- 门禁全部为 true：identity、lowering、units、qcp_goals_match_lowered、proofs_regenerated、compile（98 个本次新编译模块，未复用 .vo）、final_check_modules、print_assumptions、nonemptiness_witness、intrinsic_difftest、call_closure。
- Print Assumptions：911 个证明义务（NEON + x86 + 比较器 + 策略）逐个检查，只出现 `assumptions-allowlist` 中的公理（QCP/CNotation 的 `sizeof_*`、`eval_addr*` 等基础公理，`functional_extensionality_dep`、`propositional_extensionality`、`Classical_Prop.classic` 及 ClassicalDedekindReals 的 `sig_*`）。无 `Admitted`、无新公理；`gates.check_no_forbidden_text` 对全部自写 .v 与生成脚本通过。
- 非空性见证：`proof/witness/NonEmpty.v` 证 `equivalent_pre_satisfiable`（Statement.v 由 `spec.c::equivalent` 的 QCP goal 生成），日志 `VektoWitness-NonEmpty.log`，公理只有 `functional_extensionality_dep` 和 `sizeof_*`。
- 调用闭包：`equivalent`、两个 kernel、`compare_outputs` 及其辅助函数均有证明过的函数体；NEON 15 个、x86 18 个 intrinsic（共 32 项，含 `qcp_copy___m*` 结构体拷贝原语）全部来自共享合同库。
- 总耗时：各步骤累计 46071 s CPU-wall（32 并发，实际墙钟约 3 小时；机器负载 300–700，Coq 慢于空载）。最慢单个 coqc 约 1650 s（NEON 块 c023），低于 7200 s 上限；整核 QCP：AVX2 约 20 s、NEON 约数分钟；未触发 OOM。

## 源与身份（`impl/` 逐字节原版，XNNPACK `867d5a34`）
- A：`impl/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-neon-u32.c`，sha256 `24d6ab2d0a0f229094c1b704d95ac7e5087b38035e4709512e7766b23a01f010`。
- B：`impl/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-avx2-u16.c`，sha256 `1f2e59ba1d02bf2516efa021eea1de38ff7a83a7afd7cd697c4e4e2843f07f62`。
- 参数：`struct xnn_qs8_f32_cvt_params`（`scalar.zero_point`、`scalar.scale`）。其余哈希见 `ledger.json`。

## L1 分析（反例）——原始 A ≢ B 保留
- A：`vdupq_n_s16(-zp)` 把 `-zp` 截成 16 位，`vaddw_s8` 在 16 位做加法，再符号扩展——16 位回绕。B：`_mm256_set1_epi32(zp)` + `_mm256_sub_epi32`——32 位回绕。
- 两者对 zp ∈ [-32640, 32640] 完全一致（`difftest/r1/boundary.json`，65281 个 zp 全部一致，其外全部有 lane 不同）。
- 反例：`zp=32641, x=-128`；`zp=-2147483647, x=-128, scale=1.0`：AVX2 `4effffff`，NEON `c3010000`。`zp=-32768` 也不同（`-zp` 在 16 位回绕）。
- XNNPACK 是否接受：`xnn_init_qs8_f32_cvt_scalar_params`（`src/microparams-init.c:1226`）原样写入 int32 zp，不检查；但张量量化参数创建时 `check_zero_point`（`src/tensor.c:50-68`，qint8 分支拒绝 [-128,127] 之外）校验，调用点 `tensor.c:332`、`:375`。故库路径上 zp 总在 int8 范围，与 CONDITIONS C-007 一致。
- 差分（`difftest/r1/result.json`，`logs/diff_r1.log`；AVX2 用 gcc 原生，NEON 用 qemu-aarch64）：
  - 类别 A（全部 int8 x × 全部 int8 zp × 多种 scale）4,259,840 lane：0 不相关，512 个仅 NaN 载荷不同（x86 `0xFFC00000`/首操作数静默化，AArch64 `0x7FC00000`）。
  - 类别 C（尾部 1..7）：0 不相关，20 个仅 NaN 载荷不同。宽 zp（B、B2、D）：大量不相关 lane（反例来源）。
- 观察关系对 NaN 只看"是 NaN"，所以 NaN 载荷差异在关系下相关；其余 lane 数值（比特）相等。

## 条件（均写在 `spec.c` 的 `Require`，`ledger.json` 同步）
| 编号 | 内容 | 依据 |
|---|---|---|
| C-007 | `-128 <= zero_point <= 127` | XNNPACK 的 zp 为 int8（见上），原版在此外不等价 |
| W16-local-1 | `Zlength X == batch + 7` | 两个 kernel 都是 `XNN_OOB_READS`，最后一次向量加载最多越界读 7 字节；XNNPACK 调用方提供 `XNN_EXTRA_BYTES`（与 C-015 同类）。**候选，待监督者审** |
| W16-local-2 | `batch <= 2^61-1` | 单个输出缓冲 4·batch 字节可表示（ptrdiff_t）。候选 |
| W16-local-3 | `0 < batch` | 两个 kernel 开头 `assert(batch != 0)`。候选 |
- 不弱化的域：x 为全部 int8；scale 为全部 float（含 Inf/NaN/次正规/负数，XNNPACK 另要求正规正数，我们不加此限制）；batch 任意正数。

## 环境前提（`ledger.json`）
NEON：AArch64，`FPCR.RMode=RN`，`FZ=0`，`DN=0`；x86：MXCSR 为 RNE，DAZ/FTZ 关闭。`vmulq_f32`/`_mm256_mul_ps` 的 NaN 符号/载荷在合同里不建模（观察关系看不到）。

## 修改清单
- **规则工具：** 仓库 `tools/rvv_ptr_lower` v1.11.0（sha256 见 `ledger.json`，副本在 `tools-vendor/`，check.py 每次现场重新运行并与 `proof/lowered/` 逐字节比对）。x86：`--isa x86` X-C 出参形式，50 处改写。NEON：v1.11.0 的 R29 上提嵌套调用，输出与上一轮的临时副本输出一致（`evidence/lowered-neon-v111` 保留对照）。无手改源码，无 manual-rewrites（本包未遇 do-while 崩溃）。上一轮使用的临时 `tool-v111/` 与 `proof/lowered/neon-v111-r29/` 已删除。
- **intrinsic 合同库：** `contracts/neon`、`contracts/x86`（共享、按 ISA 一份，sha256 在 ledger）。合同均为函数式（具名 Coq 函数作用于输入 lane）；`intrinsic_difftest` 门禁对每个具名函数跑 6000 例（NEON 14 项、x86 14 项具名函数，覆盖 32 个 intrinsic 中的真指令；纯转发或结构体拷贝类条目不另测），结果 `evidence/intrinsic-difftest-summary.json`：全部 0 mismatch；`vmulq_f32`/`_mm256_mul_ps` 分别有 1972/3211 例仅 NaN 类相同（载荷不同），其余完全一致。
- **证明：** 逐 VC 生成器 `proof/gen/gen_proofs.py`（通用战术 `vc_auto`，各 32 块并行），手写战术在 `proof/gen/manual_{neon,x86}.py`（循环不变式建立/保持、尾部、返回）。本轮新增 x86 的 `partial_solve_wit_114/121/122/123/124` 手写战术：`pre_process` 末尾的 `entailer_with (lia||nia||int_auto)` 在这几条上极慢（超 1500 s），改用 `X86Auto.v` 里新增的 `pre_fast`，并用 `vc_undef_addr` 处理 `(4+2)*s` 形式的地址。`X86Auto.v` 还修了 `vc_fin`/`vc_resid`。
- **门禁修正：** `proof/lib/gates.py` 的禁字检查原先把 `From AUXLib Require Import … Axioms …` 里的模块名 `Axioms` 当作声明；新增 `strip_requires` 去掉 `Require` 语句后再查。其余禁字（Admitted/admit/Axiom/Parameter/Variable/Hypothesis/Abort/Declare/Conjecture）不变。
- 比较器 `compare_outputs`、观察关系 `spec/observation.{h,v}`、`spec.c::equivalent` 在上一轮已写好，本轮未变。

## 需监督者审核的点
1. W16-local-1/2/3 三个候选条件（尤其 `Zlength X == batch + 7`）。
2. `qcp_copy___m*` 结构体拷贝原语作为合同库条目（NEON 向量是带标量字段的值结构体，QCP 前端对其拷贝生成该原语；合同为"逐字段复制"，已列入 ledger 的 limits）。
3. `qcp_assert`：作为证明义务处理，不是假设。
4. 部分正确性：QCP 的 VC 证明是部分正确性，无终止性定理（ledger 的 limits 已写）。

## 发现的问题 / 备注
- QCP `pre_process` 在 `entailer!` 做不完的目标上最后一步尝试极慢（见上），已用 `pre_fast` 绕开。NEON 单元的 VC 也慢（每块 1500 s 量级），整体在机器负载 300–700 下仍能在 `--jobs 32` 下约 3 小时跑完。
- Bash 工具侧：后台作业必须直接用 `run_in_background` 起，`nohup … &` 在调用结束时被杀；含 `\!` 的 Write 创建文件要 `sed` 掉（本轮 manual_x86.py 里的 `entailer\!` 就是这样导致 c025 词法错误，已修）。
- 重试：final1（禁字门禁误报 `Axioms`）、final2（c025 `entailer\!`）、final3（`proof/coq/VcvtX86` 中已提交的块与再生成不符，重新拷贝生成块）、final4（通过）。
- 收尾：无残留 coqc/qcp 进程；包树内无 .vo/.glob 等构建产物（`dev/` 为草稿区，含各次运行目录）。
