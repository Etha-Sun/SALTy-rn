# w31-intr-neon 报告

## 0000. v1.6：`qcpo_vld1q_f32` / `qcpo_vld1q_u32` 逐 cell 定义状态（监督者 11-11 17:30Z，c05 maxpool `[Some,None,Some,None]`）
**状态：完成。`python3 check.py --jobs 32 --run-dir runs/check13` rc=0，`pass: true`（6 个门禁 OK；121 个算子、184 053 个用例；11 个包 189 条交叉核对引理不变；QCP 解析 132 个声明；B1 扫描 319 个 VC、0 个重复地址；无残留进程）。** 只改这两个 load 合同，其余声明逐字不变；`../intrinsics-v1/` 未动。
- **资源表示（用 QCP 自带谓词，不新造 Assertion）：** `FloatArray::mixed_full(base, n, S)` / `UIntArray::mixed_full(base, n, S)`，`S : list (option fp32)`（u32 为 `list (option Z)`）。合同：`Require 0 <= idx && idx+4 <= n && p == pointer_offset(base,idx,T) && mixed_full(base,n,S) * UIntArray::undef_full(qcp_r->s,4)`，`Ensure exists R, n_vld1q_f32_mix_rel(idx,S,R) && mixed_full(base,n,S) * UIntArray::full(qcp_r@pre->s,4,R)`（u32 同形，`n_vld1q_u32_mix_rel`）。`n_*_mix_rel`：每个 lane 是 32 位模式；`Znth (idx+j) S None = Some v` 的 lane 恰为 `bits32 v`（u32：`w32 v`），`None` 的 lane 任意（R47 同类假设）；cell 资源逐个原样归还。`NeonLib.v` 新增 `some_all`、`some_pre` 两个辅助函数。
- **向后兼容引理**（`NeonLibFacts.v`，已证，公理白名单内）：纯关系层 `ld1q_{f32,u32}_mix_iff_part`（v1.4 前缀形 `part_rel idx m L R` ⇔ `mix_rel idx (some_pre L u) R`，`Zlength L = m`）、`ld1q_{f32,u32}_mix_implies_old` / `old_implies_ld1q_{f32,u32}_mix`（最早的全已定义形 `S = some_all L` ⇔ `R = n_vld1q_* (win_get idx 4 L)`）、`ld1q_*_mix_lane`；辅助 `Znth_some_pre`、`Zlength_some_pre`、`some_pre_0`。v1.4 的 `n_*_part_rel`、`relb_ld1q*_part` 保留。
- **空间层兼容（QCP 策略 + 可靠性证明）：** QCP 不会自动把 `full` 变成 `mixed_full`（先试过，老形态调用者报 "Cannot derive the precondition"）。`neon_array.strategies` 新增规则 3–10（Float/UInt 各 4 条）：全已定义 `full(p,n,l)` ↔ `mixed_full(p,n,s)`（要求 `s == some_all(l)`）；v1.4 前缀形 `full(p,m,l)*undef_full(pointer_offset(p,m,T),u)` ↔ `mixed_full(p,n,s)`（要求 `s == some_pre(l,u)`、`n == m+u`，check `0 <= u`）；两个方向都有（调用前、调用后）。规则 1–2（`undef_full(_,0)` 擦除）保留。全部 10 条可靠性证明在 `neon_array_strategy_proof.v`（用 QCP 的 `full_to_mixed_full`、`mixed_full_to_full`、`undef_full_to_mixed_full`、`mixed_full_merge/split_to_mixed_full`、`mixed_full_to_undef_full`），无 Admitted。`neon_array_def.h` 新增 `Import Coq Require Import NeonLib.NeonLib` 与 `full/undef_full/mixed_full/some_all/some_pre` 的 Extern，所以**消费者编译策略 goal/proof 时要加 `-Q <NeonLib 目录> NeonLib`**（`wrap_qcp.sh` 已加第二个参数，默认 `<outdir>/../lib`）。策略里类型实参写法 `some_all{fp32}(l)`（QCP 策略语言要求显式 `{类型}`）。
- **门禁里的兼容检查：** `check.py` 合同步骤的 QCP 单元现在包含 4 个调用者：`t_vld1q_{f32,u32}_oldform`（旧资源 `full(base,n,L)`、旧后置、`where S = some_all(L)`）和 `t_vld1q_{f32,u32}_prefix`（v1.4 资源与后置 `part_rel`、`where S = some_pre(L,u)`），符号执行均通过（它们的 VC 没有逐个证明，同 v1.4）。
- **差分测试：** 伪算子 `vld1q_f32_part`/`vld1q_u32_part` 换成 `vld1q_f32_mix`/`vld1q_u32_mix`（各 750 用例 × -O0/-O2）：随机 16 位掩码选哪些 cell 已定义（含前缀、`0x5555`/`0xAAAA` 交替、全定义、随机洞），真实指令的输出只比较已定义 lane 的比特，未定义 lane 只要求是 32 位模式；Coq 侧 `relb_ld1q*_mix` 对 `ngen 16 (fun k => if testbit mask k then Some … else None)` 检查。
- **未覆盖（请注意）：** 任意洞形状的**具体资源**（如 c05 的 `full(out,1,[a]) * undef_full(out+1,1) * full(out+2,1,[p]) * undef_full(out+3,1)`）到 `mixed_full` 的合并，本轮没有加通用策略；这类调用者要用 QCP 库引理 `full_to_mixed_full`/`undef_full_to_mixed_full`/`mixed_full_merge_to_mixed_full` 自己拼出 `mixed_full(out,4,[Some a;None;Some p;None])`（合同本身对 `mixed_full` 是恒等，已在 `t_qcpo_vld1q_*` 里通过）。如果要库里提供"相邻 full/undef 段 → mixed_full"的通用规则，需要另一轮。
- sha256（`runs/check13/status.json`）：`NeonLib.v 24c268f3…`、`NeonLibFacts.v bb12b9b9…`、`neon_contracts.h 7a8fc6c9…`、`neon_types.h ca50fb0b…`（不变）、`NeonLibLengths.v 3f51523a…`（不变）；`strategies/neon_array.strategies fff83697…`、`neon_array_strategy_proof.v 460f4e99…`、`neon_array_def.h ae15187a…`。
- 重试：`check12` 因 Chk 文件里用了 `Znth`（该文件没导入）失败，改 `nth (Z.to_nat k)` 后 `check13` 通过；中途还有若干次 Coq 小错误（`Zlength_map` 不存在、`nth_In` 参数、`sizeA` 名字、split 引理参数顺序），均在草稿里修掉。

## 000. v1.5：`qcpo_vld1q_u32` 同样允许窗口里有未定义的 cell（监督者 11-11 16:12Z，c07 argmaxpool 请求）
**状态：完成。`python3 check.py --jobs 32 --run-dir runs/check11b` rc=0，`pass: true`（6 个门禁全 OK）。** 与 v1.4 完全同形，只改 `qcpo_vld1q_u32`；其余合同逐字不变（`neon_contracts.h` 中除该行外与 v1.4 相同；QCP 仍解析 132 个声明）。`../intrinsics-v1/` 未动。
- **新合同**：`UIntArray::full(base, m, L) * UIntArray::undef_full(pointer_offset(base, m, unsigned int), u)`，`n == m + u`，`L : list Z`；后置 `exists R, n_vld1q_u32_part_rel(idx, m, L, R)`；已定义 lane（`idx+j < m`）= `w32 (Znth (idx+j) L 0)`，其余 lane 只是某个 32 位模式（R47 同类假设，见 DESIGN §11）。调用者的 `where` 要多绑 `m`、`u`（旧形态 `m = n, u = 0`）。
- **向后兼容引理**（`NeonLibFacts.v`，已证）：`ld1q_u32_part_lane`、`ld1q_u32_part_implies_old`（⇒ `R = n_vld1q_u32 (win_get idx 4 L)`）、`old_implies_ld1q_u32_part`。
- **策略**：`neon_array.strategies` 新增规则 2（`n == 0` 时擦掉 `UIntArray::undef_full`），`neon_array_strategy_proof.v` 新增 `neon_array_strategy2_correctness`（用 QCP 的 `UIntArray.undef_full_empty`），`neon_array_def.h` 加了对应 Extern。我没有先测 QCP 是否已内置这条规则（沿用 v1.4 FloatArray 的经验直接加规则；规则可靠性已编译）。`check.py` 合同步骤新增旧形态调用者 `t_vld1q_u32_oldform`，符号执行通过；其 VC 同 v1.4 没有逐个证明。
- **差分测试**：新增 `vld1q_u32_part`（750 用例 × -O0/-O2，只比较已定义 lane 的比特）；库共 121 个算子、184 053 个用例。11 个包交叉核对仍 rc=0。
- 新 sha256（`runs/check11b/status.json`）：`NeonLib.v b58d989b…`、`NeonLibFacts.v 767940fb…`、`neon_contracts.h 1afdc3ed…`、`neon_types.h ca50fb0b…`、`NeonLibLengths.v 3f51523a…`（不变）。
- 使用者注意：`vld1q_u32` 的 kernel 包必须 `include strategies "neon_array.strategies"`（带规则 2），并把 `neon_array_strategy_proof.v` 放进编译。
- 重试/环境：第一次 `runs/check11` 是我用 `&` 后台启动，被工具回收杀掉（无 PASS/FAIL，非失败），改用 `run_in_background` 重跑 `check11b` 通过。完成后 bash 工具卡死（连 `echo` 都超时），工具恢复后已补跑 B1 扫描：`python3 ../../w18-qcp-byvalue-audit/work/tools/scan_goal.py runs/check11b/wrap/qcp` → 313 个 VC、检查 106 个 LHS points-to 原子、**0 个重复地址 VC**（v1.4 时 308 个）。补跑后 `pgrep` 无残留 coqc/qemu/check.py 进程。

## 00. v1.4：`qcpo_vld1q_f32` 允许窗口里有未定义的 cell（监督者 11-11 裁定，c05 maxpool 请求）
**状态：完成。`python3 check.py --jobs 32 --run-dir runs/check10` rc=0，`pass: true`。** 只改了这一个合同和相关引理；其余 131 个声明逐字不变（QCP 解析 132 个声明；11 个包的交叉核对仍然 rc=0、189 条引理、公理只在白名单内）。`../intrinsics-v1/` 未动。
- **新合同**（`neon_contracts.h`）：数组 = 前 `m` 个 cell 已定义（`FloatArray::full(base, m, L)`）+ 后 `u` 个未定义（`FloatArray::undef_full(base+m, u)`），`n == m + u`，窗口 `idx..idx+3` 在数组内；后置 `exists R, n_vld1q_f32_part_rel(idx, m, L, R)`，资源原样归还。已定义 lane（`idx+j < m`）等于 `bits32 (Znth (idx+j) L)`；未定义 lane 只是"某个 32 位模式"。适用范围（前缀已定义、后缀未定义）和 R47 同类假设写在 `DESIGN.md` 第 11 节。调用者的 `where` 需要多绑定 `m`、`u`（旧形态：`m = n, u = 0`）。
- **向后兼容引理**（`NeonLibFacts.v`，已证，公理白名单内）：`ld1q_part_implies_old`（新后置 ⇒ `R = n_vld1q_f32 (win_get idx 4 L)`，当 `idx+4 <= m`，即 `m = n` 时）、`old_implies_ld1q_part`（反方向）、`ld1q_part_lane`。
- **一处需要说明的前提：** 旧调用者手里是 `FloatArray::full(base,n,L)`，新 Require 里的 `FloatArray::undef_full(_, 0)` 需要 QCP 策略规则才能自动消去——QCP 对 FloatArray 没有内置的这条规则（我先试过，QCP 报 "Cannot derive the precondition"）。库新增 `lib/neon/strategies/neon_array.strategies`（一条规则：`n == 0` 时擦掉 `FloatArray::undef_full`）和已编译的可靠性证明 `neon_array_strategy_proof.v`（用 QCP 自带的 `FloatArray.undef_full_empty`）；使用新合同的 kernel 包要 `include strategies` 这个文件（W02 等包里已有等价的规则 6）。`check.py` 的合同步骤新增了一个"旧形态调用者"`t_vld1q_f32_oldform`（持有旧资源、期望旧后置、`where m = n, u = 0`），QCP 符号执行通过。**没有**逐个证明它的 VC（后置 VC 需要 `Zlength L = n`，来自 `FloatArray::full`，留给真实调用者的证明）。
- **差分测试：** 新增伪算子 `vld1q_f32_part`（750 个用例 × -O0/-O2）：随机缓冲区里取任意 `m`（含 `m < off` 全未定义、`m` 落在窗口中间、`m` 超出窗口），真实 `vld1q_f32` 的输出必须满足 `relb_ld1q_part`——**只比较已定义 lane 的比特**，未定义 lane 只要求是 32 位模式。原来的全定义用例（`vld1q_f32` 475 个）保留。库总计 120 个算子、183 303 个用例。
- 文件 sha256：`NeonLib.v 07e0b3ab…`、`NeonLibFacts.v 2cc30e8b…`、`neon_contracts.h bb15bdc4…`、`NeonLibLengths.v` 与 v1.1 相同（`3f51523a…`）、`strategies/neon_array.strategies 153f5009…`、`neon_array_strategy_proof.v 71e9cb6c…`（完整值见 `runs/check10/status.json`）。B1 扫描：308 个 VC，0 个重复地址。
- 重试：`runs/check6` 因旧形态调用者 QCP 报不能消去 `undef_full(_, 0)` 失败；加了策略后 `check7/8/9` 又因为我的 `check.py` 编译 goal 时没带策略路径失败（脚本问题，与合同无关），`check10` 通过。


## 0. v1.1 补项（监督者 2026-11-11 请求，合并 c01–c07 的 NEON 项）
**状态：NEON 部分全部完成，`python3 check.py --jobs 32 --run-dir runs/check5` rc=0，`status.json` pass=true。** v1.1 库在 `work/lib/neon/`；`../intrinsics-v1/` 未改动（v1 的合同头 132−108 = 24 个新声明之外，旧 108 个声明逐字相同：与 v1 头 diff 没有被删除/改动的行）。
c02、c05 没有 NEON 项；RVV 项（c01/c02/c03/c04/c05/c07 里的 `__riscv_*`）和 HVX 不属于本库，未处理。重复的项只做一次。

### 新增项（24 个 intrinsic，均为 `qcpo_` 出参合同 + 具名 Coq 函数 + 长度引理 + 逐比特差分）
**批 1（c01，8 项）**
| intrinsic | 语义（对照 Arm ARM 指令） | Coq 函数 |
|---|---|---|
| `vmov_n_s8` | DUP Vd.8B：标量转 int8_t（mod 2^8）复制 8 次；差分另含字面量 `INT8_C(0xf0)/0x0f/0x80/0x7f`、`-128`、`255` 的真实 C 转换 | `n_vmov_n_s8` |
| `vld1q_s32` / `vld1q_dup_s32` | LD1：IntArray 窗口（base+idx），lane = 32 位模式 | `n_vld1q_s32`、`n_vld1q_dup_s32` |
| `vmovl_s8` | SSHLL #0：符号扩展到 16 位 | `n_vmovl_s8`（`nl_movl_s8`） |
| `vshl_n_s8` | SHL：左移 0..7，截到 8 位 | `n_vshl_n_s8`（`nl_shl8`） |
| `vand_s8` | AND（8 个字节）| `n_vand_s8` |
| `vmlal_lane_s16` | SMLAL（按元素）：acc + s16(b[i])·s16(v[l])，不饱和，mod 2^32，l∈0..3 | `n_vmlal_lane_s16`（`nl_mlal_s16`）|
| `vshrq_n_s32` | SSHR：算术右移，**n∈1..32**（合同的 Require 为 `1 <= n <= 32`）| `n_vshrq_n_s32`（`nl_shr_s32`）|
**批 2（c03、c04、c07，16 项）**
| intrinsic | 语义 | Coq 函数 |
|---|---|---|
| `vdupq_lane_f32`（c03）| DUP Vd.4S, Vn.S[l]：比特模式复制，不经浮点运算（NaN 不变），l∈0..1 | `n_vdupq_lane_f32` |
| `vmovq_n_f32`（c04）| 与 `vdupq_n_f32` 同义，独立合同 | `n_vmovq_n_f32` |
| `vfmaq_laneq_f32`（c04）| FMLA（按元素）：a[j] + b[j]·v[l]，单次舍入，FPMulAdd NaN 规则，l∈0..3；C 层合同用两值关系 `exists R, n_vfmaq_laneq_f32_rel(...)`（编译器可能先把 lane 展开成向量再交换乘数）；指令层用内联汇编核对 | `n_vfmaq_laneq_f32`、`n_vfmaq_laneq_f32_rel` |
| `vld1q_lane_f32`（c04）| LD1 {Vt.S}[l]：只读一个 float（base+idx 窗口，frame 保持），替换 lane l，其余 lane 的比特不变 | `n_vld1q_lane_f32` |
| `vst1q_lane_f32`（c04）| ST1 {Vt.S}[l]：只写一个 float；至少 1 个 undef 单元的前缀形式 | `n_vst1q_lane_f32` |
| `vzip1q_f32` / `vzip2q_f32`（c04）| ZIP1/ZIP2：`[a0;b0;a1;b1]` / `[a2;b2;a3;b3]` | `n_vzip1q_f32`、`n_vzip2q_f32` |
| `vdupq_n_u32`、`vaddq_u32`（c07）| DUP / ADD，mod 2^32 | `n_vdupq_n_u32`、`n_vaddq_u32` |
| `vcgtq_f32`（c07）| FCMGT（寄存器）：有序大于，任一操作数为 NaN 则 0；±0 相等；结果全 1 或 0 | `n_vcgtq_f32`（`nl_fcgt`）|
| `vbslq_u32`（c07）| BSL：逐位选择，一般掩码（与 `vbslq_f32` 同函数 `nl_bsl32`）| `n_vbslq_u32` |
| `vget_low_u32` / `vget_high_u32`（c07）| 前两个 / 后两个 lane | `n_vget_low_u32`、`n_vget_high_u32` |
| `vld1q_u32`（c07）| LD1：UIntArray 窗口 | `n_vld1q_u32` |
| `vst1q_u32` / `vst1_u32`（c07）| ST1：至少 4 / 2 个 undef 单元的前缀形式 | `n_vst1q_u32`、`n_vst1_u32` |
worker 草案已按手册核对：`vshrq_n_s32` 的位移范围（1..32，不是 0..31）、`vmlal_lane_s16` 的 lane 范围（0..3）与"非饱和"、`vcgtq_f32` 的 NaN/±0 行为、`vld1q_lane_f32` 的 frame 与"其余 lane 不变"、`vfmaq_laneq_f32` 的单次舍入；这些由差分测试在真实指令上逐比特确认（第一次 `check.py` 运行 `runs/check4` 暴露的唯一失败是我的 harness 里 u32 存出缓冲区的哨兵值写错，已修；库函数本身第一次就与硬件一致）。
`vmov_n_s8` 的 `INT8_C(0xf0)`：C 的整型字面量转 int8_t 是编译器的工作（得 -16），库合同接收已转换的 `int8_t`；差分用真实字面量调用核对了这个转换。
拷贝辅助：新增的寄存器类型（s8x8、s16x8、s32x4、f32x2、f32x4、u32x4、u32x2）在 v1 里都已有 `qcp_copy_*`，没有新类型，无需新增拷贝合同。

### 数字
- 差分测试：119 个 intrinsic（v1 的 95 个 + 24 个新的），**182 553 个用例**（v1 为 145 358）；新增 24 项合计 **37 195 个用例**（`vshrq_n_s32` 3840 含全部 32 个位移量，`vdupq_lane/vmovq_n/vfmaq_laneq/vzip1q/vzip2q/vcgtq_f32` 各 3200，含各类 NaN、±Inf、±0、次正规数、最大/最小有限数、整数边界），每个用例对 -O0 和 -O2 的真实输出各比较一次。`vfmaq_laneq_f32` 直接调用与固定顺序的 FMLA 指令在 3200 个用例上 -O0/-O2 都完全相同（关系仍保守保留）。
- 合同：132 个声明 QCP 解析通过；恒等包装 303 个 VC 的 goal 经 coqc 类型检查；缺陷 B1 扫描 303 个 VC、102 个 LHS 点对点原子、0 个重复地址（`scan_goal.py`）。
- 交叉核对未被破坏：11 个包仍然 rc=0，189 条引理，`Print Assumptions` 只出现白名单公理。
- `check5` 步骤耗时：difftest 301 s，crosscheck 52 s，总共约 6 分钟。
- v1.1 文件 sha256：`NeonLib.v 29dcf7b215d7e003ede9cdd95c962fa1e02caae0cc722c1026be246ed869c34f`；`NeonLibFacts.v e8078e75…`（与 v1 相同）；`NeonLibLengths.v 3f51523a6ab2eca4c7b608a50cb2d7d63d57ab0a45d2d7ea303d775eaab76db2`；`neon_contracts.h 14c197ebe338678a4ea8d584428fa3ca6a033e8bd193a86e6c3ff1eb202f21bb`；`neon_types.h ca50fb0b…`（与 v1 相同）；`difftest/neon_dt.c 9add3b99…`（完整值见 `runs/check5/status.json`）。
- 重试记录：`runs/check4` 失败（上述哨兵值），`runs/check5` 通过。上一轮开始的 `runs/check3` 被会话中断，未使用。
- 生成器的改动：`neon_table.py`（新项）、`gen_hdr.py`（立即数的下界进入合同；`ldlane` 合同模板；`IntArray` 外部声明）、`gen_dt.py`（字面量用例 `lit`、`ldlane`、`noswap`、u32 标量）、`gen_chk.py`（对应的 Coq 核对）。

---

# 第二阶段报告

## 结论
**NEON 统一合同库已写成并通过本次从空目录运行的 `check.py`（见下方"最终命令"）。**
库含 95 个 intrinsic（含 W19/W25/W26 会用到的）+ 13 个 `qcp_copy_*` 拷贝辅助，全部是 out-parameter（`qcpo_`）合同、一个 Coq 模型、一个合同头文件；
对真实 AArch64 指令做了 **145 358 个比特级用例 × （-O0、-O2 两份真实输出）** 的差分测试；
11 个含 NEON 合同的包（W02、W04、W12、W14、W15、W16、W17、W21、W22、W24、W27）各有一个交叉核对文件，共 **189 条已编译的引理/反例**（status.json 的 `lemmas` 计数），`Print Assumptions` 只出现 STANDARD 白名单里的 4 个公理。
**监督者要求的两件事已查清，结论见第 1 节：**
1. W22 的 NEON **函数层合同没有** `no_nan_prod`，`vmulq` 合同的 NaN 比特在函数层可达输入上不忠实；但**不影响** `cvt_neon_list` 和 `equivalent`（NaN→0 与 payload 无关，已证 `w22_chain_nan`）。
2. W27 的 `-ffp-contract=off` 前提**确实影响反例本身**：Cex.v 的两个见证输入在 clang 默认编译的 NEON 原版上**不再成立**（与 FMA3 一致）；但"NEON 原版 ≠ FMA3 原版"的**结论在所有测试的编译选项组合下仍成立**，只是见证换了。
**未完成/未证明的部分**写在第 5 节（W22 `vcvtnq_s32_f32` 对全部 2^32 个比特模式的证明只做了 16384 个结构化模式的计算核对；W22 列表级形状引理、W12/W17 的存取形状引理、`qcp_copy_*` 的原函数体差分测试未做）。

## 最终命令与产物
```
python3 check.py --jobs 32 --run-dir runs/check2     # rc=0，status.json: pass=true；耗时约 8 分钟（difftest 398 s，crosscheck 83 s）；日志 logs/check2.out
```
- 第一次完整运行 `runs/check1`：前 5 个门禁通过；第 6 步的"公理白名单"检查器把 `Print Assumptions` 输出里的标题行 `Axioms:` 误当成公理名而失败（脚本缺陷，与证明无关）；修正后重跑为 `runs/check2`。（重试记录）
- 步骤：generate（由 `gen/neon_table.py` 重新生成头文件/Coq 长度引理/harness，与已存文件逐字节比较）→ sources（库与交叉核对源码中无 `Admitted/Axiom/Parameter/admit`）→ library（coqc `NeonLib.v`、`NeonLibFacts.v`、`NeonLibLengths.v`）→ contracts（QCP 解析全部 108 个合同声明；对每个合同生成"规格=合同本身"的恒等包装函数，符号执行得到 243 个 VC，coqc 类型检查全部 goal）→ difftest（真实 intrinsic，zig cc/clang 20.1.2 aarch64 -O0 与 -O2，qemu-aarch64-static 7.2.0 运行，`FPCR` 必须读到 0；重新生成 Coq 数据，coqc 每个 `Chk_<op>.v`）→ crosscheck+assumptions（复制各包 NEON Coq 文件并核对 sha256，编译，编译 `crosscheck/<pkg>/Xcheck.v`；真实指令的 `hwcex` 数据在本次运行里生成；对全部引理 `Print Assumptions`）。
- 没有任何 `--update*` 开关；`status.json` 记录完整命令行、库文件 sha256、各步骤结果。
- 库文件 sha256（写进各消费包的 ledger）：`NeonLib.v b9bcf898b6e0…`、`NeonLibFacts.v e8078e7578a9…`、`NeonLibLengths.v 6a18e0128791…`、`neon_contracts.h a459b5ddedd4…`、`neon_types.h ca50fb0b604b…`（完整值见 `status.json`）。

## 库的内容（`lib/neon/`，设计见 DESIGN.md，按监督者 8 项裁定实现）
| 文件 | 内容 |
|---|---|
| `NeonLib.v` | L0 比特/符号视图（`s8/s16/s32/w8/w16/w32/sat`），L1 lane 函数（浮点按 Arm ARM 伪代码：`nl_fmul/fadd/fsub/fdiv/fmax/fmin/fabs/fneg/fsqrt/fma(FMLA)/fmls/mla/mls/scvtf/fcvtns`；整数 `nl_smax8…`），L2 寄存器函数 `n_<intrinsic>`（95 个），L3 内存窗口 `win_get/n_vld1*/n_vst1*`，`regbits/regsplit/regcast`，C 层关系（`relb_*`，`n_vmulq_f32_rel` 等） |
| `NeonLibFacts.v` | 关系的可读形式（`*_rel_iff`）、`regcast_same`、位运算与 32 位模式的互换、NaN 位判定与 Flocq `is_nan` 的联系、符号读法互为逆等 |
| `NeonLibLengths.v`（生成） | 每个寄存器函数的 `Zlength` 引理 |
| `neon_types.h`（生成） | shim 类型草案：一个数组字段 `s`，cell = 与 lane 同宽的无符号类型（`unsigned char s[16]` 等），AArch64 only |
| `neon_contracts.h`（生成） | 108 个合同。载入：`p == pointer_offset(base, idx, T)`、`0<=idx`、`idx+N<=n`；存出：`N <= m` 的 undef 前缀；`vmulq/vaddq/vfmaq/vfmsq/vmlaq/vmlsq` 用紧的两值（或四值）关系 `exists R, n_*_rel(...)`；`vmlaq/vmlsq` 前提 `-ffp-contract=off`，`vfmaq/vfmsq` 单次舍入；lane 立即数写完整范围 |
| `difftest/` | `neon_dt.c`（生成）：对每个 intrinsic 的结构化（特殊值两两组合）+ 随机用例，真实 intrinsic，-O0/-O2；对 `vmulq/vaddq/vfmaq/vfmsq/vmlaq/vmlsq` 另用内联汇编固定操作数顺序测指令层，并用"形参顺序对调"的包装函数测 C 层；对 `vsubq/vdivq/vmaxq/vminq/vmax` 测对调后是否仍等于确定性函数 |
| `gen/` `check.py` `crosscheck/` `tools/` | 表（唯一的 intrinsic 清单）、各种生成器、门禁、交叉核对 |
W19/W25/W26 需要的 intrinsic（`vdivq/vsubq/vaddq/vfmaq/vshlq_n_u32/vrshlq_s32/vmulq_s32/vmlaq_s32/vsubl_s8/vdup_n_s8/vdupq_n_s32/vqtbl4q_u8` 等）已在 95 个之内；`vqtbl4q_u8` 的表参数在 shim 里取 64 个字节的扁平数组（与 `uint8x16x4_t` 的内存布局一致）。

## 1. 监督者要求专门查清的两件事

### 1.1 W22：NEON 函数层证明是否带 `no_nan_prod`？
- **没有。** `w22…/proof/bridge/bridge.c:20-29` 里 `xnn_f32_qs8_vcvt_ukernel__neonv8_u32` 的合同前置条件只有 `batch`、指针、`Zlength(A) == batch/4+4`、`-32768 <= zp <= 32767`；`sc` 与 `A` 是任意 fp32。`no_nan_prod` 只出现在顶层 `spec.c` 的 `equivalent`（`spec.c:58`）。也没有别的条件排除 NaN 乘积。
- 所以 `neon_vmulq_f32 := fp32_mul` 的 NaN 比特（QCP 的 `0x7F800001`）在函数层**可达**：输入 lane `0x7FC12345`、scale `1.0f`（或 `+Inf*0`）：硬件 `0x7FC12345`（`inf*0` 得 `0x7FC00000`），合同 `0x7F800001`。`w22_mul_cex`、`w22_mul_list_cex`、`w22_mul_not_hw`（真实指令数据里 264/400 行不符）是机器检查的反例。
- **对结果的影响：没有。** 该中间寄存器之后只有 `vcvtnq_s32_f32`，而它对**任何** NaN 返回 0（`w22_cvtn_isnan`，包的函数；库侧 `nl_fcvtns` NaN→0）。已证引理 `w22_chain_nan`：只要硬件乘积是 NaN，包的 `cvt_neon_lane zp sc x` 就**等于**用库的硬件函数算出的整条 lane 链（`hw_chain`）。因此函数层规格 `cvt_neon_list` 对 NaN 乘积在硬件上也成立，`equivalent` 不受影响。（NaN 乘积的判定链接：`w22_nan_link`，库的 NaN 乘积蕴含包的 `fp32_mul` 是 NaN。）
- 非 NaN 乘积：`w22_mul_nonnan`（库乘法 = `fp32_mul`）已证；`neon_vcvtnq_s32_f32` 与库 `nl_fcvtns` 相等**只对 16384 个结构化模式做了计算核对**（`w22_cvtn_family_checked`，每个指数域 × 32 类尾数 × 两种符号，含 NaN/Inf/次正规/舍入平局边界），不是对全部 2^32 的证明，见第 5 节。

### 1.2 W27：`-ffp-contract=off` 前提与反例（只报告，不改包）
实测脚本：`cex_w27/run.sh`（两个 Cex.v 见证）与 `cex_w27/sweep.sh`（W27 自己的 10 645 个用例文件 `difftest/cases.bin`）；日志 `logs/w27-cex-n16.txt`、`logs/w27-cex-sweep.txt`。被测的是 W27 `impl/` 里**逐字节原版**（sha256 `4bce2e30…`、`d716807a…`），NEON 用 zig cc(clang 20.1.2) aarch64 + qemu 运行，FMA3 用本机 gcc/clang。
- **Cex.v 的两个见证（n=16）：**

| 构建 | 溢出见证 lane0 re | 有限见证 lane0 re |
|---|---|---|
| NEON `-ffp-contract=off`（W27 的前提） | `7fc00000`（NaN） | `bea2c2f8` |
| NEON clang 默认（`on`，vmlaq/vmlsq 融合成 FMLA/FMLS）、-O0 与 -O2 | `ff800000` | `bea2c2fb` |
| NEON `-ffp-contract=fast` | `7f800000`（+Inf！） | `bea2c2fa` |
| FMA3 gcc 默认 / gcc `off` / clang 默认 | `ff800000` | `bea2c2fb` |

  即：**在 clang 默认编译下，NEON 原版在两个见证上与 FMA3 一致，Cex.v 的 `vcmul_not_related` 与 `vcmul_not_related_finite` 的具体输入不再给出反例。** 它们只在"每次乘法都舍入"的编译（`-ffp-contract=off`，XNNPACK 自己只对 GCC 加）下成立。
- **但"NEON 原版 ≠ FMA3 原版"的结论不依赖编译选项：** 用 W27 的 10 645 个用例，4×NEON/FMA3 构建组合全部有不相关的用例：

| NEON | FMA3 | 不相关用例 | 其中 n<16 | 其中 n≥16 |
|---|---|---|---|---|
| clang 默认 | gcc 默认 | 6832 | 4432 | 2400 |
| clang 默认 | gcc `-ffp-contract=off` | 6183 | 4005 | 2178 |
| clang 默认 | clang 默认 | 6183 | 4005 | 2178 |
| `off` | gcc 默认 | 9617 | 3980 | 5637 |
| `off` | gcc `off` | 5610 | **0** | 5610 |
| `off` | clang 默认 | 5610 | 0 | 5610 |
  最小见证（clang 默认 NEON 对 gcc/clang FMA3）：n=1，`ar=3fbe112b ai=bfcd14b4 br=3fb9845a bi=3fabef77`，虚部 NEON `bea7b5d7`、FMA3 `bea7b5d8`（1 ulp）。
- 另外：W27 的条件结论"`0 ≤ n < 16` 时 `cmul_neon = cmul_fma3`"（`Equiv.v`）也只在 NEON `off` 时成立；NEON 用 clang 默认时 n<16 就有 4005–4432 个用例不相关。
- **对 E3-27 的含义（交监督者定）：** 原版不等价的**判决**稳，但**形式化证明**（`Cex.v`）是相对于"vmlaq/vmlsq 两次舍入"的前提的；用 clang 默认构建时包里的合同描述的不是那个二进制。库里已有 `vfmaq/vfmsq`（单次舍入）合同，W27 可用"NEON 融合模型 + FMA3 模型"重新推出一个在 clang 默认下成立的反例（例如上面的 n=1 见证）。XNNPACK 的 `CMakeLists.txt:382-388` 只在 `CMAKE_CXX_COMPILER_ID STREQUAL "GNU"` 时加 `-ffp-contract=off`。

## 2. 与硬件不符的合同（更新，第一阶段 A1–A3、B1 的机器检查版）
所有"不符"都由真实指令数据（本次运行里重新生成）和 Coq 里的计算证明支持。
- **W27 `vmulq_f32/vmlaq_f32/vmlsq_f32`**（A1）：包的 `neon_mul_ps/mla_ps/mls_ps` 在 NaN 结果处给 QCP 的 `0x7F800001`。真实指令行里 `mul` 264/400、`mla` 2281/2800、`mls` 2276/2800 行不符（`w27_mul_not_hw/w27_mla_not_hw/w27_mls_not_hw`）；具体：`0x7FC12345 * 1.0`：硬件 `0x7FC12345`，合同 `0x7F800001`（`w27_mul_cex`）。在 W27 的 spec 下可达（无 NaN 条件），观察关系不看 NaN 比特，不影响其结论。
- **W22 `vmulq_f32`**（A2）：见 1.1。
- **W02 / W15 的确定性 `vmulq`**（A3）：`neon_mul_ps`/`neon_mul` 在**指令层**与库 `nl_fmul` 相等（已证 `w02_mul_lane`、`w15_mul`）；但 C 层 intrinsic 不保证操作数顺序。实测（`logs`/`runs/check2/difftest`，3200 个用例/每个 op）：-O2 下"形参对调"的包装函数里 `vmulq_f32` 与指令结果不同 376 例，`vaddq_f32` 379 例；-O0 为 0。`vfmaq_f32` 在 -O0/-O2 都有 285 例直接调用就与"操作数顺序固定的 FMLA"不同；`vfmsq_f32` -O2 下 2673 例；`vmlaq_f32` -O2 下 613 例、`vmlsq_f32` 265 例。全部在库的关系（vmulq/vaddq 两值、vfmaq 两值、vfmsq 四值、vmlaq 四值、vmlsq 两值）之内（门禁通过）。`vmaxq/vminq/vsubq/vdivq/vmax` 对调后与确定性函数完全一致（0 例不同，-O0 与 -O2），所以这几个保持确定性合同。
- **W27 `vmlaq/vmlsq` 前提**（B1）：同 1.2。库把 `vmlaq/vmlsq`（两次舍入，前提 `-ffp-contract=off`）与 `vfmaq/vfmsq`（单次舍入）分开。
- W16 的 `n_mul_ok` 比库的关系松、且包含它：**已证** `w16_mul_rel`（库允许的每个结果都满足包的 `fp32_mul_ok`）。

## 3. 交叉核对结果（`crosscheck/<pkg>/Xcheck.v`，`runs/check2/crosscheck/xc/<pkg>/`）
证明方式：包文件逐字节复制并核对 sha256；同表示的函数直接 `reflexivity`；表示不同的写出视图（`regsplit/regbits`、`s8/w8`、`of32/bits32`）后证等式；有限域（8 位 × 8 位）用计算判定；浮点 NaN 分支手证。

| 包 | 引理数 | 结果 |
|---|---|---|
| W02 | 28 | `neon_ld1q/st1q/st1/st1_lane/get_low/get_high/dup_f32/movn/dup_s32/clt/bsl/reinterpret/sqrt` 的列表函数与 lane 函数全部**等于**库函数（`neon_mul_ps`：指令层等于 `nl_fmul`，见 2）；`nan_bits/snan_bits/quiet_bits` 等于库的 `isnan/issnan/quiet` |
| W24 | 15 | 同上子集（sqrt、ld1q、st*、get*） |
| W27 | 28 | 同 W24 + `ld1q_at`（= `n_vld1q_f32 ∘ win_get`）；**`vmulq/vmlaq/vmlsq` 与硬件不符**（反例，见 2）；非 NaN 时相等；`vmlaq` 融合差异的具体输入（`w27_mla_fused_differs`） |
| W14 / W21 | 21 / 21 | `neon_fmax` = 库 `nl_fmax`（含 sNaN/qNaN 顺序、±0）；`lane32/pack32` = `regsplit/regbits`；`vmaxq/vmax/vpmax/vget_lane/vget_low/high/vld1q/vld1/vld1_dup/vld1q_dup` 的合同形式 = 库函数 |
| W15 | 13 | `neon_mul`（指令层）、`neon_abs/f2i/i2f/and/orr/clt/bsl/sel2` = 库函数（有符号 int 视图 `w32/s32`） |
| W16 | 9 | `n_addw16`、`n_cvt_s32_f32`（借包自己的 `fp32_of_Z_c_eq`）= 库；`n_mul_ok` ⊇ 库关系（已证）|
| W22 | 14 | 整数 lane 函数（`vqmovn_s32/vqaddq_s16/vqmovn_s16` 的有符号形式）= 库；vmulq 不符（反例）；NaN 乘积的整条链等于硬件链（已证）；`vcvtn` 16384 个结构化模式的计算核对 |
| W12 | 16 | `lane8u/lane8s/pack8` 视图；`s8_max/s8_min/u8_max/u8_min` 与库的 SMAX/SMIN/UMAX/UMIN（256×256 全域计算判定）；64 位寄存器 `vmax/vmin`（s8/u8）；`ext8` = 库 `n_vext_s8` |
| W17 | 15 | 同 W12 的视图；`zmax/zmin` 全域；`vpmax/vpmin`（s8/u8）= 库 |
| W04 | 9 | `lane8/pack8` 视图；`zmax`；`vpmax_s8` = 库 |
所有"引理"都用 `Print Assumptions` 检查：只出现 `Classical_Prop.classic`、`ClassicalDedekindReals.sig_not_dec/sig_forall_dec`、`FunctionalExtensionality.functional_extensionality_dep`（STANDARD 白名单），没有 `addr_of_arrow_field_inv`。

## 4. 统计
- 第一阶段盘点：76 个 intrinsic、110 个合同化名字、159 个具名 Coq 函数。
- **语义有差异（硬件不符）的 intrinsic：3 个**（`vmulq_f32`、`vmlaq_f32`、`vmlsq_f32`；涉及 W22、W27；W02/W15 的 C 层确定性假设另算），其余各包的具名函数：能直接证明等价或只是命名/形状不同，见第 3 节（本轮覆盖的函数：W02 13+，W24 7，W27 10，W14/W21 各 12，W15 9，W16 5，W22 8，W12 12，W17 10，W04 5）。
- 同名不同义的 Coq 函数在库里统一：`pack32`（W14 的"两个 32 位拼 64 位" 与 W22 的"四字节拼 32 位"）由 `regbits 32/regbits 8` 取代；`neon_mul_ps`（W02/W27）由 `nl_fmul`（硬件）取代。
- 差分测试：95 个 intrinsic，145 358 个用例，每个用例对 -O0 与 -O2 各比较一次，全部比特相等（relation 类按关系判定）。QCP：108 个合同声明解析通过，243 个 VC 的 goal 类型检查通过；B1 扫描 `w18…/tools/scan_goal.py runs/…/wrap/qcp/flat_goal.v`：243 个 VC、66 个 LHS 点对点原子、**0** 个重复地址（缺陷 B1 未出现）。

## 5. 未完成 / 局限（诚实说明）
1. **W22 `neon_vcvtnq_s32_f32` = `nl_fcvtns` 只做了 16384 个结构化模式的计算核对，没有对 2^32 个模式的 Coq 证明**（思路：解码 `fp32_of_bits`、`rne_zdiv` 对称性；估计需要 100+ 行）。第 1.1 节的 `w22_chain_nan` 不依赖这一点；非 NaN 乘积的整条链等式**因此没有证明**。
2. **列表级/形状引理没做**：W22 的 `neon_vcombine_*_list/vext/vreinterpret/vst1_lane_*_list`、`pack16/pack32(字节)` 与库的有符号视图；W12/W17 的按值逐字段 `vld1q/vdupq/vst1/vget_low/vreinterpret/vst1_lane` 合同（它们在包里没有除 `pack8/lane8` 之外的具名 Coq 函数，行为由差分测试覆盖，库里已有对应函数）；W14 的 `tail_red` 等 kernel 专用组合函数。
3. **`qcp_copy_*` 的差分测试没做**（结构体赋值，门禁最低要求第 6 条要求执行原函数体）；`unaligned_store_u16/u32` 按裁定 6 不进 NEON 库。
4. 差分测试的"真实指令"是 **qemu-aarch64 7.2.0**（软件浮点实现 Arm 伪代码），不是真实硅片；FPCR 在运行时核对为 0（RN, FZ=0, DN=0）。其他编译选项（例如 `-O3`、`-ffast-math`）未测；`vmaxq/vminq` 的"编译器不交换操作数"只在 -O0/-O2 两种选项下观察到。
5. QCP 合同只做了解析 + 恒等包装的 goal 类型检查（证明了合同与 `NeonLib.v` 的签名一致、规格自洽），**没有**在一个真实 kernel 上做过整核符号执行；`undef_full(p+N, 0)` 与 `emp` 互推（用于"恰好 N 个"是特例）的 QCP 引理没有核对。载入合同的 `where` 需要 kernel 侧绑定 `base/idx/n/L`（W14/W27 已是这样做）。
6. 库的 shim 类型（数组字段 + 无符号 cell）和规则工具配置的落地（裁定 8）需要监督者安排。

## 6. 修改清单与新发现
- 不改任何包、规则工具、仓库其他文件；包的 NEON Coq 文件只作为只读复制放进运行目录。
- 库设计相对 DESIGN.md 的变动：`quiet` 取 `if fman<2^22 then b+2^22 else b`（与包写法一致，对所有 NaN 正确）；`fexp/fman/fsgn` 写成 div/mod；`nl_fmax/nl_fmin` 的 ±0 平局不用 `Z.land/lor`（`if fsgn x then …`）；`vfmsq` 的 C 层关系为四值（实测编译器可把取负绑在任一乘数上，也可交换顺序）。
- 新发现：(i) clang 对 `vfmsq_f32` -O0 生成 `fneg b; fmla acc, c, -b`（操作数顺序与 ACLE 表面顺序相反），-O2 的 NaN 符号又不同；(ii) W27 的 `Cex.v` 见证随编译选项失效（1.2）；(iii) QCP `fp32_*` 的单一 NaN `0x7F800001`（signaling）已在两个包（W22、W27）里造成与硬件不符的合同。
- 重试：见"最终命令"；调试过程中 W14 的 `kmax` 引理曾因 Ltac 无限循环超时，改写后通过；没有残留的 coqc/qemu 进程。

## 7. 文件
`DESIGN.md`（设计）、`inventory.json`（第一阶段盘点）、`lib/neon/`、`gen/`、`crosscheck/`、`check.py`、`cex_w27/`、`probe/`（第一阶段的探针）、`logs/`、`runs/check2/status.json`。
