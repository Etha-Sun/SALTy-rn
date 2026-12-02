# W21 / E3-10 报告：f32-rmax NEON u16-acc4（A）⇔ AVX u32-acc4（B）

## 结论
**完成（有条件）：在 [VEKTO-C-017]（`Init` 与 `X[0..n)` 均无 NaN）下 A ≡ B 已证，`proof/check.py` 从空目录 rc=0；原版 A、B 在 NaN 输入上不等价，这是主结果。结论比原规格窄。**

- **主结果（原版不等价）：** `n=1, Init=NaN, X=[1.0]` 时 A=NaN、B=1.0。形式化在 `proof/bridge/Cex/Cex.v`（`original_kernels_not_equivalent`，由 `check.py` 的 Cex 门禁编译，公理只用白名单中的经典公理）。整核实测在 `logs/diff_kernels.json`（1924 例，QEMU NEON 对真机 AVX，gcc/clang -O0/-O2 四个 AVX 构建一致）：nan_init 127/127、nan_lane 117/120、nan_pos 34/54、nan_sparse 368/452 观察不等；nonnan 452 例及 ±0/±Inf/负数/全 NaN 等其余类别全部观察相等（±0 的比特差异在"数值相等或都是 NaN"下相等）。最小反例 `logs/min_cex.json`。NaN 分歧计作一个错误族（XNN-005，P-NaN 裁定）。
- **P-NaN 判断：不存在简单修复，因此采用 C-017，结论比原规格窄。** NEON `FMAX` 传播 NaN；x86 `MAXPS(a,b) = a>b ? a : b`，无序（含 NaN）时返回第二操作数，所以 AVX 结果取决于 NaN 的位置。交换操作数只会让 NaN 在累加器里"粘住"，但会丢掉后到的输入 NaN；同时保证两侧 NaN 传播需要额外的 `cmpunord` + `blendv`/`or`，那是另一个程序，不是小改动。故不提供 `variants/` 程序。XNNPACK 的测试（`test/rminmax.cc:62`）用 `std::max` 参考和 `DatatypeGenerator<float>`（`src/xnnpack/buffer.h:973-978`，NaN 被冲成 0），NaN 不在其测试域内。
- 条件：`spec.c` 里 `[VEKTO-C-017]`，ledger 的 `conditions` 恰好只有 C-017，附依据与原始不等价结果。**待监督者审核。**

## 最终命令、退出码、运行目录
- `timeout 14400 python3 proof/check.py --jobs 32 --run-dir work/scratch/final_run`（包装脚本 `dev/run_final.sh`，先 `rm -rf` 运行目录；在 `env-exec.sh` 下），**rc=0**，日志 `logs/final.log`，状态 `scratch/final_run/status.json`（`passed: true`，29 个本地 Coq 模块全部新编译，`reused_experiment_vo_files: false`）。
- 全部门禁为 true：`identity`、`lowering`（vendored 工具 v1.12.1 逐字节重放）、`units`（单元与工具输出 token 一致，只多注释/合同）、`qcp_goals_match_lowered`（QCP 重新生成的 goal 与 `proof/lowered/` 逐字节一致）、`goal_scan_b1`、`compile`、`final_check_modules`、`print_assumptions`（279 个证明义务，全部落在 `proof/assumptions-allowlist.txt` 内）、`nonemptiness_witness`、`original_inequivalence_cex`、`intrinsic_difftest`、`call_closure`。
- 无 OOM。运行结束后 `pgrep -x coqc` / `pgrep -x qcp` 均为 0。

### B1 扫描
`python3 proof/lib/scan_goal.py proof/lowered/*/*_goal.v`（同时是 check.py 的门禁）：
`TOTAL: 372 VCs, 3071 LHS atoms examined, 0 VCs with duplicate-address LHS in 6 files`。（NEON 核 156 VC、AVX 核 157 VC、bridge 10、comparator 23、两个 strategy 12+14。）

### 非空性见证
`proof/witness/NonEmpty.v`：语句由 `gates.py` 从 QCP goal `equivalent_safety_wit_1` 的假设生成，实例 `batch=4, X=[1.0], Init=1.0`，输入在 40、`out_neon` 在 44、`out_avx` 在 48；公理只有白名单经典公理与 QCP 的 sizeof 参数。

## 包结构（v2）
`impl/`（5 个原版文件，sha256 在 ledger）；`spec.c`（只含 `equivalent`）；`spec/observation.v`（`outputs_related` = `fp32_eq` 或两边都是 NaN）；`proof/bridge/`（`bridge.c`、`RmaxF32/`、`RmaxX86/{MaxV,EqLink}.v`、`Cmp/`、`Cex/`）；`proof/coq/`（两核的 Lanes/strategy/hand 证明）；`proof/lowered/`（工具输出与 QCP goal）；`contracts/{neon,x86}/`（每 ISA 一个共享合同库）；`proof/check.py`；`ledger.json`；`tools-vendor/`（规则工具 v1.12.1：`rvv_ptr_lower.py` sha256 `930b533a166fa5d4…`，`config.json` `267352191be4140b…`，`config-neon-xc.json` `5b066e6ffacca38e…`，完整值在 ledger）。

## 修改清单（每项理由）
- **规则工具输出，无手改。** NEON：`--isa neon --preprocessed --config config-neon-xc.json --entry xnn_f32_rmax_ukernel__neon_u16_acc4`（X-C，避开 B1）；x86：shim 预处理单元（`-mavx`）→ `--isa x86 --preprocessed --config config.json`。没有 `manual-rewrites/`。
- **新增条件：** C-017（依据见上）。
- **新增 shim / 合同库：**
  - `contracts/x86/{AvxLists.v, decls.h, Model.v, include/…}`：W21 为 f32-rmax 写的 AVX 合同库（命名空间 `X86Lanes`：`x86_maxps`、`avx_max256_list`、`avx_loadu_ps_list`、`avx_set1_list`、`avx_reduce_list`、`avx_tail_red` 等），**建议并入共享 x86 库**。合同是函数式的；唯一的"存在量词"是 AVX 核的 `exists R, fp32_eq(R, rmax_values(...))`，因为零最大值的符号取决于 lane 顺序（+0 与 −0 比较相等），观察关系本来就不区分 ±0。
  - `contracts/neon/…`：NEON 合同库沿用既有 `NeonLanes.v`（`vmaxq_f32`→`neon_fmax` 等）。
  - `xnn_max_f32`、`xnn_loadu_f32`、`xnn_set1_f32`、`xnn_reduce_max_f32`、`load_tail_reduce_minmax_f32` 作为普通函数证了函数体（没有走平凡转发 wrapper 捷径）。
- **intrinsic 差分测试（忠实性证据，非证明）**，`scratch/final_run/difftest/summary.json`：NEON（qemu-aarch64）vmaxq_f32 6000、vmax 4000、vpmax 4000、vget_lane 4000、get_low/high 各 2000、vld1/vld1_dup/vld1q/vld1q_dup 各 2000、原版 `load_tail_reduce_minmax_f32` 6000；x86（本机 gcc -mavx）max256 4000、max128 2000、max_ss 2000、movehl/movehdup/cast/extractf128/cvtss/set1 各 500、loadu 1000、`xnn_reduce_max_f32` 2000、原版 `load_tail_reduce_minmax_f32` 4000。**全部 0 例不符。** 用例池含 ±0、非规格数、Inf、各类 NaN 与随机位型。NEON 侧 QEMU 有 1 次重试（`qemu_retries: neon 1`）。
- **环境前提（ledger）：** NEON：AArch64 小端，FPCR.RMode=RN、FZ=0、DN=0；x86：x86-64 AVX（VEX-256，不用 FMA/AVX-512），MXCSR.RC=RNE、DAZ=0、FTZ=0；RVV/HVX 未使用。

## 过程中的重试与问题
- 背景编译脚本第一次什么也没做：heredoc 把 `#!` 写成 `#\!`，已修（`sed`）并 `chmod +x`。
- 第一次最终运行失败于 `RmaxAvx-Lanes`：`Cannot find a physical path bound to logical path MaxV with prefix RmaxX86`。`MaxV.v`/`EqLink.v` 只在开发树 `dev/coq/RmaxX86/`，没进包。已复制到 `proof/bridge/RmaxX86/` 并加入 `check.py` 的命名空间与编译列表，重跑后 rc=0。
- 两个核各有一个同名的 strategy Module Type（内容不同），`gates.py` 的义务表改成按命名空间解析。
- Witness 里 `unfold UINT64_MAX` 失败，改成 `vm_compute; intro H; discriminate H`。
- Bash 工具环境：`ps` 看不到其他调用里的后台作业，所以开发期"进程不在"不代表作业已死；以最终运行日志为准。

## 局限
- 部分正确性（QCP VC 可靠性），无终止性定理。
- 两个核单元都是工具输出加注释；两侧都来自 shim 预处理单元，shim 头文件（`contracts/{neon,x86}/include`）替换系统 intrinsic/std 头和 `common.h/microparams.h/reduce.h`（保值宏：`XNN_INLINE=inline`，`XNN_UNLIKELY(c)=(!!(c))`）。
- `qcp_assert` 每单元声明 `Require c != 0`，所有 assert 都是证明义务。
- QCP/Coq/AUXLib/SimpleC 按安装版本复用；其公理见 `proof/assumptions-allowlist.txt`（含 QCP 的 sizeof/eval_addr_expr 等参数，属 QCP C 模型的信任基）。
- 合同库属可信的 ISA 模型，由差分测试佐证；x86 差分在本机真机上运行（MXCSR 默认）。

## 发现的问题与下一步
1. XNN-005（NaN 分歧）：建议把本包的 Cex 与整核差分数据归档为证据。
2. G-R24w（AVX 按值向量形参体内被写）已由仓库工具 v1.12.1 解决，不再阻塞。
3. 请监督者：审核 C-017；决定是否把 W21 的 `contracts/x86` 并入共享 x86 合同库。
4. 复检命令：`/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir <空目录>`。

## 补充（2026-11-09 12:05Z，仓库工具升到 v1.14.0）
包内 vendored 的是 v1.12.1（已钉 sha256，`check.py` 逐字节重放，rc=0）。收到 v1.14 通知后，我用仓库 v1.14.0（`rvv_ptr_lower.py` sha256 `6c77a19e……fedd3`，仓库 `config.json`/`config-neon-xc.json`）在同一份 shim 预处理单元上重跑了两侧（`dev/cmp114.sh`，输出在 `scratch/v114/`，不进包）：两侧 rc=0，`unit.normalized.c`、`*.proto.h`、`qcp_*_ptr_ops.h` 与 `proof/lowered/` **逐字节相同**；`unit.lowering.json`/`unit.normalization.json` 只有 `tool` 版本号字段不同。结论：R43–R46 对本包的两个单元都不触发，所以没有重新生成单元、没有重跑 QCP/Coq；包保持 v1.12.1 钉死版本。若监督者要求包内工具也换成 v1.14，只需替换 `tools-vendor/` 并重新运行 `--update-lowered`，再从空目录跑一次 `check.py`（预计需要约 25 分钟）。

---
# 修补轮 v3（2026-11-09，AUDIT 门禁最低要求第 3 条）
**结论：完成。新目录 `work/pkg-v3/`，从空目录 `check.py --jobs 32` rc=0；旧包（`work/` 顶层 `impl/ spec.c proof/ …`）原样保留。** 条件结论（C-017）与原版不等价主结果不变，规格含义没改。

## 修改（只做指定项）
1. **新门禁 `original_inequivalence_c_level`**（`pkg-v3/proof/lib/cexrun.py`，`check.py` 在 `original_inequivalence_cex` 之后调用）：直接编译 `impl/` 里未修改的两个 kernel（先逐字节核对与 `benchmark/XNNPACK/src/f32-rminmax/gen/` 相同）——NEON 用 zig cc aarch64，在 qemu-aarch64-static 上运行；AVX 用本机 gcc、clang 各 -O0/-O2（`-mavx`）。运行两个实验：
   - `min_cex`：命名反例 `n=1, Init=NaN, X=[1.0]`（A=`7fc00000`，B=`3f800000`，四个 AVX 构建一致）及两个位置变体；
   - `diff`：1924 例整核差分（种子 21，与报告所述相同），含 A 对精确模型、B 对 MAXPS 逐 lane 模型的核对。
2. **期望值文件进包并由门禁逐字节比较：** `proof/cex/expected/min_cex.json`、`proof/cex/expected/diff_kernels.json`（内容与之前的 `logs/*.json` 语义相同，已核对；门禁不一致即失败）。另外门禁独立断言：命名反例在每个构建里成立；`nan_init` 127/127 观察不等；各 NaN 类均有不等且全为"NaN vs 非 NaN"；无 NaN 类（nonnan、neg、zero_*、zeros*、allnan、inf）0 不等；两个模型核对 0 不符。harness（`proof/cex/harness.c`）、`cexrun.py` 与两个期望文件的 sha256 记入 `ledger.json`（`intrinsic_contract_libraries.difftest_harness`），identity 门禁核对。
3. **`status.json` 记录完整命令行**（`command_line`：`python3 proof/check.py --jobs 32 --run-dir …`）；`check.py` 去掉 `--update-lowered` 与 `--stop-after`（现在不存在任何开关能改写 `proof/lowered/` 或让部分运行报告通过）。
4. 其余文件与旧包逐字节相同（`impl/`、合同库、`proof/lowered/`、证明、`tools-vendor/` 仍是钉 sha256 的 v1.12.1；v1.14 比对结论见上一节，输出逐字节相同）。唯一的结构性改动：`tools-vendor/root/` 里指向仓库根的 4 个相对符号链接多加了一层 `../`（包目录深了一层）。

## 最终命令与结果
- `cd pkg-v3; timeout 7200 python3 proof/check.py --jobs 32 --run-dir work/scratch/final_run_v3`（包装脚本 `dev/run_final_v3.sh`，在 `env-exec.sh` 下），**rc=0**，日志 `logs/final_v3.log`，`scratch/final_run_v3/status.json`（`passed: true`，13 个门禁全 true，29 个本地模块新编译）。
- C 级结果（`status.json` 的 `cex_c_level`）：witness A=`7fc00000`，四个 AVX 构建 B=`3f800000`；`nan_init` 不等 127/127（四个构建）；QEMU 各 1 次尝试（无重试）。
- B1 扫描：`python3 proof/lib/scan_goal.py proof/lowered/*/*_goal.v`：`TOTAL: 372 VCs, 3071 LHS atoms examined, 0 VCs with duplicate-address LHS in 6 files`（也是门禁）。
- 无 `--update*`；无残留 coqc/qcp（`pgrep` 为 0）。

## 重试
第一次 v3 运行：C 级门禁已通过，但 `intrinsic_difftest` 编译失败（`src/xnnpack/common.h not found`）：`tools-vendor/root/` 的相对符号链接在新目录深度下指错。已修（`dev/fixlinks.sh`），整个运行从空目录重来，rc=0。

## 其他门禁最低要求核对（本包）
第 1 条（合同与证明合同完全相等，仅归一化空白）由 `check.py` 的 `gates.contract(...) == norm(bridge...)` 完成；第 2 条 difftest 每次运行重新生成 Coq 数据并重新执行；第 5 条工具钉 sha256；第 6 条辅助函数（`load_tail_reduce_minmax_f32` 等）的差分测试执行原函数体（summary 中 "original load_tail_reduce_minmax_f32"、"original xnn_reduce_max_f32"）。
