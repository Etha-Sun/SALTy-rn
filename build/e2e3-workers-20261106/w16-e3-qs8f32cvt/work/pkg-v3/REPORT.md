# W16 v3 修补报告：E3-25 qs8-f32-vcvt（NEON u32 ↔ AVX2 u16）

本目录 `work/pkg-v3/` 是审计修补后的新包；旧包（`work/` 下的 `proof/`、`REPORT.md` 等）原样保留。

## 结论

**完成（有条件，条件与旧包相同）：** 按监督者 11-09 审计要求，把 `qcp_vmulq_f32` 与 `qcpo__mm256_mul_ps` 的 NaN 合同改弱后，两个原版 kernel 在 C-007 与三条候选条件下仍然等价；`proof/check.py` 从空目录运行，rc=0。规格（`spec.c`、观察关系、输入域）没有改。无条件的原始结论 A ≢ B 仍保留（见旧包 `REPORT.md` 的 L1 分析：zp 超出 [-32640, 32640] 时不同）。

## 最终命令与结果（监督者 11-09 12:45Z 裁定后的最终版）
- 命令：`cd work/pkg-v3-moved && python3 proof/check.py --jobs 32 --run-dir work/dev/m1`（`dev/run_pkg.sh pkg-v3-moved m1`；外层 `timeout 21600`；运行目录运行前为空）。`pkg-v3-moved` 是 `pkg-v3` 的整目录拷贝（`cp -a`，同在 `work/` 下），**从拷贝处跑通即证明包可搬动**。
- **rc=0**，日志 `logs/m1.out`（副本 `pkg-v3/evidence/check-moved-m1.out`），`evidence/check-moved-m1-status.json`：`command_line` 是完整命令行，`development_switches = {update_lowered: false, stop_after: null}`，`package` 为拷贝路径。
- 全部门禁为 true：identity（含与固定版本 XNNPACK 的逐字节比对）、lowering、units、qcp_goals_match_lowered、proofs_regenerated、compile（98 个本次新编译模块）、final_check_modules、print_assumptions（911 个义务，只出现白名单公理，无 `addr_of_arrow_field_inv`）、nonemptiness_witness、intrinsic_difftest（28 项 0 不符）、**original_inequivalence_c_level（新增）**、call_closure。
- 之前的 `f1`（pkg-v3，未含新门禁）同为 rc=0，证据 `evidence/check-f1*`，保留作对照。
- B1 扫描：`scan_goal.py proof/lowered/qcp` → `TOTAL: 992 VCs, 32027 LHS atoms examined, 0 VCs with duplicate-address LHS in 7 files`（11-09 之后 goal 文件未再变化）。
- 耗时：各步骤累计约 36223 s（32 并发，机器负载 300–450）。

## 11-09 12:45Z 补两项最低要求（未改任何证明）
- **第 4 条（开发开关）：** `--update-lowered`、`--stop-after` 保留为开发开关，但：带任一开关都不可能得到 `passed=true`（运行到最后会在 `status.update(passed=True)` 之前 `assert not (args.update_lowered or args.stop_after)` 失败；`--stop-after` 在中途就返回，`passed` 保持 false），且 `status.json` 记录 `development_switches`。正式运行不带这些参数。
- **第 3 条（原版不等价在 C 级现场复现）：** 新增 `proof/lib/cexrun.py`、`proof/cex/harness.c`、`proof/cex/expected_results.json`（哈希在 `ledger.json` 的 `cex_c_level`，identity 门禁核对）。
  - identity 门禁新增：`impl/` 两个源文件与 `benchmark/XNNPACK`（`git rev-parse HEAD` 以 `867d5a34` 开头）里对应文件逐字节相同。
  - 门禁用 `impl/` 里未改动的源码：A=`qs8-f32-vcvt-neon-u32.c` 用 `zig cc -target aarch64-linux-musl` 编译、在 `qemu-aarch64-static` 上跑；B=`qs8-f32-vcvt-avx2-u16.c` 用本机 `gcc -O2 -mavx2` 编译运行；包含路径指向 `benchmark/XNNPACK` 与 stub-include，不经任何规则工具改写。共 225 个用例（witness 3、wide 40、agree 139、int8 43），输入后补零保护字节（kernel 是 XNN_OOB_READS）。
  - 断言：(1) 三个 witness（batch=1、scale=1.0）A、B 都是非 NaN 且不相关，并核对确切比特：zp=-2147483647,x=-128 → A=`c3010000`、B=`4effffff`；zp=32641,x=-128 → A=`46fffe00`、B=`c7000100`；zp=-32768,x=0 → A=`c7000000`、B=`47000000`（注：zp=-32768 配 x=-128 时两者相等，旧报告"zp=-32768 不同"需配 x≥0 才成立）。(2) 20 个 [-32640, 32640] 之外的 zp，输入为整个 int8 范围，每个都至少有一个不相关 lane（共 10240 lane 中 7684 个不相关）。(3) 24 个范围内 zp（含 Inf/NaN/次正规/零/负 scale，整个 int8 范围，以及 1..100 的各种尾部长度）所有 lane 相关（25648+1072 个 lane，0 不相关，1 个仅 NaN 载荷不同）。(4) 结果与包内 `expected_results.json` 逐字节（JSON 相等）比较，不一致即失败。
  - `expected_results.json` 由开发命令 `python3 proof/lib/cexrun.py --write-expected` 生成（仅开发用，门禁不调用）；两次独立运行（生成、门禁）结果相同。qemu 重试次数记入 status（本次 A=1，即无重试）。
  - 范围说明：用例里 zp 不限于 int8（这是"无条件"的原版反例）；条件 C-007 下的结论由 Coq 证明负责，C 级门禁的 `int8` 类与范围内 `agree` 类是对照。

## 修改清单（只涉及 NaN 合同及其下游）
1. **合同（弱化）：**
   - NEON `qcp_vmulq_f32`：`Ensure exists c0..c3, n_mul_ok(a_i,b_i,c_i) && … && store(&__return.s_i, float, c_i)`。
   - x86 `qcpo__mm256_mul_ps`：`Ensure exists R, avx_mul_ok(X, Y, R) && …UIntArray::full(qcp_r->s, 8, R)`。
   - 关系：`fp32_mul_ok a b r := r = fp32_mul a b ∨ (isNaN (fp32_mul a b) ∧ isNaN r)`（`LaneBase.v`）。乘积不是 NaN 时结果必须逐比特等于 IEEE 乘积；乘积是 NaN 时（含任一输入为 NaN，也含 0×Inf）结果只断言是 NaN，不再断言规范 NaN。x86 的 `avx_mul_ok` 还要求每 lane 在 [0, 2^32)。
   - 理由：硬件的 NaN 符号和载荷依 ISA 与操作数顺序而定（x86 默认 NaN 为 0xFFC00000，AArch64 为 0x7FC00000）。我把"NaN 乘积"理解为包括 0×Inf（审计原文只写了"输入有 NaN"），因为 x86 对 0×Inf 也不是规范 NaN；如监督者只想放宽输入含 NaN 的情形，请指示。
   - 合同仍然是共享库里每 ISA 一份、其余 intrinsic 合同保持函数式；仅这两条是关系式。
2. **内核合同（bridge.c 与证明所用逐字相同，门禁比较）：** 两个 kernel 的 `Ensure` 由 `FloatArray::full(output, batch, cvt_*_list(...))` 改为 `exists L, cvt_*_rel(zp, sc, sublist(0,batch,X), L) && FloatArray::full(output, batch, L)`。`cvt_neon_rel`/`cvt_avx_rel` 是逐 lane 的关系（`n_lane_ok`/`x_lane_ok`，即上述 mul 关系作用于 `vcvt(x-zp)` 与 scale）。
3. **Coq 库：** `LaneLists.v`（`cvt_pref`/`cvt_rel` 泛化为关系）、`NeonLanes.v`、`AvxLanes.v`（`x_mul_ok`、`avx_mul_ok`、`Znth_vec8_ok`、前缀引理）、`NeonHeap.v`/`X86Heap.v`（`n_lane_idx`、`pref8`、`lane_one`、`fa_fin_*` 改为关系版，用 `eassumption` 从调用后的 R/c_i 假设取值）、`CvtEquiv.v`（新增 `lane_ok_related`、`outputs_related_rel`：两个关系在 int8 的 zp、x 上蕴含 `outputs_related`，复用旧的 `n_lane_x_lane`）。
4. **证明：** `spec_checked.v` 的 `kor` 与 `return_wit_1` 改用上面的关系引理；`manual_x86.py` 的 entail_wit_2/4 改用 `fa_chain + loop_exists + pref_chain`，不再手写显式向量表达式；`manual_neon.py` 未改。其余 VC 用原来的通用战术，新生成的 NEON 514 条、x86 332 条 VC 全部通过（dev 模式 0 个 VCFAIL）。
5. **工具：** 用仓库 `tools/rvv_ptr_lower` v1.14.0（`rvv_ptr_lower.py` sha256 `6c77a19e228a2aa81c48b4f7a8b389049a0a22391b25d9390ef63ff90e5fedd3`，`config.json` sha256 `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`）原样放进 `tools-vendor/`，哈希在 `ledger.json`。与 v1.11 输出相比，NEON 与 x86 的降低结果只有版本号字符串不同，故未因工具升级重证；QCP goal 的变化全部来自合同修改。
6. **差分测试（门禁内，每次重跑）：** mul 两项的标签改为"satisfies `n_mul_ok`/`avx_mul_ok`"：Coq 算参考乘积，硬件结果必须等于它或两边都是 NaN，这正是 `fp32_mul_ok` 的逐 lane 判定（Python 侧 `is_nan` 取比特定义）。结果：vmulq 6000 例，4028 完全相等、1972 仅 NaN 类相同、0 不符；`_mm256_mul_ps` 6000 例，2789 / 3211 / 0。其余 26 项无变化，全部 0 不符（共 28 项）。
7. **其他：** `status.json` 新增 `command_line`；`ledger.json`/`dev/mk_ledger.py` 更新（工具版本、mul 条目说明、limits 里 NaN 一句）。

## 需监督者注意
- 11-09 裁定已接受 NaN 合同放宽到所有 NaN 乘积（含 0×Inf）。
- 旧包里待审的点不变：W16-local-1/2/3 三条候选条件、`qcp_copy___m*` 合同库条目、部分正确性。
- 观察关系仍不看 NaN 载荷；弱化后合同更接近硬件，但结论本身与旧包一致。

## 过程
- 先用 `--update-lowered --stop-after qcp` 生成新 QCP goal 并写入 `proof/lowered/qcp`（开发用，仅此一次；两个单元的 goal 与 VC 编号已变），再用 `dev/v3_gen.sh` 以与 check.py 相同的命令生成 `proof/coq/Vcvt{Neon,X86}`，最后正式运行 `f1`。
- 第一次 x86 dev 编译有 9 条 VC 失败（`assumption` 不会实例化 evar，应用 `eassumption`），修后 0 失败；NEON 第一次 dev 编译被后台 10 分钟上限杀掉，延长超时后重跑通过。除此外无失败重试。
- 无残留 coqc/qcp 进程；包内无构建产物（运行目录在 `work/dev/`）。
