# W14 / E3-09 报告：f32-rmax NEON u16-acc4 ⇔ RVV u8v（11-09 审计修补轮，新包 `pkg-v3/`）

## 结论
**完成（条件包 + 反例）：原版不等价（仅 NaN），在 `[VEKTO-C-017]`“Init 与 X 均无 NaN”条件下的整核等价已证明；本轮在 `pkg-v3/` 中修补了审计列出的三项，`check.py --jobs 32` 从空目录 rc=0。**
旧包（`work/proof`、`work/ledger.json`、上一轮报告 `REPORT-round2-v1.12.1.md`）原样保留作历史，未改动。规格含义没有改变（`spec.c` 只改了注释里的指针和标记名）。

## 最终命令与结果
```
cd work; bash dev/run_v3_final.sh g1
  = timeout 14400 python3 pkg-v3/proof/check.py --jobs 32 --run-dir dev/runs/g1     （dev/runs/g1 先 rm -rf，空目录开始；经 env-exec.sh 自动重入）
```
- 退出码 **rc=0**；运行目录 `work/dev/runs/g1`；日志 `logs/v3-final-g1.log`（末行 `rc=0`）；状态 `logs/v3-final-g1.status.json`（`passed: true`，33 个 Coq 模块本次从零编译）。
- `status.json::command_line` = `['/usr/bin/python3', 'pkg-v3/proof/check.py', '--jobs', '32', '--run-dir', 'dev/runs/g1']`（无 `--update*`）。`--update-lowered` / `--stop-after` 在 check.py 里被断言禁止产生 `passed=true`。
- 门禁全 true：identity、lowering、units、qcp_goals_match_lowered、goal_scan_b1、compile、final_check_modules、print_assumptions、nonemptiness_witness、original_inequivalence_cex、**original_inequivalence_c_level（新）**、intrinsic_difftest、call_closure。
- 无 OOM，无超时，未降低 `--jobs`；一次通过，没有重试。NEON `kernel_checked` 单个 coqc 约 1706 s。结束后无残留 coqc/qcp/qemu 进程。
- `Print Assumptions`：322 个义务，只出现白名单公理（CNotation 的 `eval_addr_expr*`、`RE_addr_of_congr`、`LE_arrow_field_congr`、`sizeof_*`、`SeparationLogic.Snaive_C_Rules64.eval_addr`、classic、funext、propext 等）。
  **`addr_of_arrow_field_inv`（监督者 11-09 禁用公理）没有出现**：对 `status.json` 与全部运行日志 grep 均为 0。

## 三项修补
1. **反例在 C 级落地（原版 kernel 上实跑）。** 新增门禁 `original_inequivalence_c_level`：`proof/lib/cexrun.py` + `proof/cex/harness.c`。
   - 对 `impl/` 里**未改动**的两个 kernel 编译并运行：A（NEON）用 `zig cc -target aarch64-linux-musl` 在 `qemu-aarch64-static`；B（RVV）用 `riscv64-linux-musl +v` 在 `qemu-riscv64-static`，VLEN 128/256/512 × `rvv_ta_all_1s` false/true 共 6 个配置。
   - 198 个用例（种子固定）：见证用例 `batch=4, X=[1.0], Init=NaN(0x7fc00000)` → **A = 7fc00000，B = 3f800000，6 个 RVV 配置都是**，不满足 `same_bits`；
     与 `Cex.v` 的常量 `nan_bits/one_bits` 互验（常量不一致即失败）；
     NaN 在 Init 或 X 里且不全为 NaN（`nan_init` 25、`nan_input` 72，每配置）→ 一律 A 为 NaN、B 非 NaN；全 NaN（25）→ 两边都是 NaN（相关）；无 NaN 对照（75）→ 两边比特完全相同（说明 harness 与观察关系没问题）。
   - QEMU 结果与包内 `proof/cex/expected_results.json` 逐字节比较（sha256 `f3a2132a…d16d53`），harness、结果文件、cexrun.py 的 sha256 记入 `ledger.json::intrinsic_contract_libraries.cex_c_level`，identity 门禁核对。
     `expected_results.json` 由开发模式 `cexrun.py --write-expected` 生成（check.py 从不调用）；门禁每次重跑 QEMU，不是只比旧哈希。每个配置 1 次尝试成功（本次无重试）。
   - Coq 层 `Cex.v`（`original_kernels_not_equivalent`）仍在，二者互相印证。
2. **tools-vendor 不依赖符号链接/目录深度。** `pkg-v3/tools-vendor/tools/rvv_ptr_lower/` 是仓库 v1.13.0 工具的普通文件拷贝（`rvv_ptr_lower.py`、`config.json`、`config-neon-xc.json`、`stub-include/`、README）；包内 `find -type l` 为 0。
   check.py 通过 `RVV_PTR_LOWER_REPO=<repo 根>`（向上搜索 `tools/rvv_ptr_lower/rvv_ptr_lower.py` 得到）让工具从仓库根解析 zig 与 XNNPACK include，不再用 `cwd`/相对深度。
   sha256：`rvv_ptr_lower.py` 6c617159…8d68d13，`config.json` 40a20251…8ab69，`config-neon-xc.json` df022550…fab7，均在 ledger 中核对（identity 门禁）。
   用 v1.13.0 重新生成 `proof/lowered/*`：`.c`/预处理单元/目标文件与旧包逐字节相同，只有工具版本号字符串（1.12.1 → 1.13.0）不同，所以 QCP 目标与手证未变。
3. **标记改名**：`spec.c`、`Cex.v`、`check.py`、`ledger.json` 中 `[VEKTO-C-候选]` → `[VEKTO-C-017]`（条件内容不变）。`spec.c` 注释里原指向 `logs/diff_kernels.json` 的话改指向新门禁（仅注释）。

## COMMON-RULES“门禁最低要求”逐条
1. 合同比较：kernel 与 comparator 的合同用全文相等比较（空白归一化），本轮新增**函数名 + 签名**比较（`gates.signature`：返回类型、函数名、形参类型与名，归一化空白，忽略 `restrict`），RVV 三个 VLEN、NEON、`compare_outputs` 都比；`qcp_bits32` 合同与 ledger 全文相等。
2. intrinsic 差分每次重跑并重新生成 Coq 数据：NEON 与 RVV（6 配置）均已在本次运行内执行（见 `dev/runs/g1/difftest_*.log`）；NEON 11 个具名函数、RVV 36 项，0 不一致，各 1 次尝试。
3. “原版不等价”在原版上 C/QEMU 级复现：见上第 1 项。
4. 正式运行无 `--update*`；`status.json::command_line` 记完整命令行。
5. 工具：包内钉住的 v1.13.0 拷贝（与仓库当前 v1.13.0 sha256 一致，拷贝来源为仓库 `tools/rvv_ptr_lower`），无私有补丁。
6. 有 C 函数体的辅助函数用作合同时差分执行原函数体：`load_tail_reduce_minmax_f32` 由 `proof/difftest/neon_dt.c` 直接 `#include` 原函数体执行（上一轮已满足，本轮未变）。

## B1 扫描
```
python3 pkg-v3/proof/lib/scan_goal.py pkg-v3/proof/lowered/*/*_goal.v      （日志 logs/v3-final-g1.scan_goal.log；check.py 的 goal_scan_b1 门禁内也跑，同结果）
→ TOTAL: 374 VCs, 3244 LHS atoms examined, 0 VCs with duplicate-address LHS in 8 files
```

## 修改清单
- 规则工具：v1.12.1 → v1.13.0（仓库版本，输出除版本号外相同）；没有新规则需求，没有手改源码、没有补丁。
- 新增文件：`proof/lib/cexrun.py`、`proof/cex/harness.c`、`proof/cex/expected_results.json`；`proof/lib/mk_ledger.py` 移入包内（生成 ledger）。
- 修改：`check.py`（新门禁、`command_line`、禁止 dev 开关通过、签名比较、`RVV_PTR_LOWER_REPO`、完成度字符串）、`gates.py`（`signature`）、`difftest.py`（`stub` 参数）、`ledger.json`（C-017、工具 v1.13.0、cex 文件 pin、limits）、`spec.c`/`Cex.v`（标记与注释）。
- 没有新增条件、公理、shim；规格含义不变。

## P-NaN 备注（只写，不实现）
NaN 处理差异是一类 bug（XNN-005 同族）：NEON `FMAX` 传播 NaN，RVV `vfmax/vfredmax` 返回非 NaN 操作数。本包结论因此**窄于原规格**：原规格无 NaN 限制，条件 C-017 排除了 Init/X 含 NaN 的输入；原版不等价的结论保留且已在 C 级复现。
简单修法的想法（未做）：NEON 内核若改用 `vmaxnmq_f32`/`FMAXNM`（maxNum 语义：只有一个 NaN 时返回另一个数），行为与 RVV 的 `vfmax` 对齐，在 `same_bits`（都是 NaN 即相关）下应当可以去掉 C-017；需要改 XNNPACK 源码，不在本轮范围。

## 发现的问题 / 下一步
- 沿用上一轮的 QCP/工具问题记录（`while(a)` 的 `size_t` 32 位截断、名字捕获、B1、X-C 下 `qcp_copy_*` 需要 store→undef），见 `REPORT-round2-v1.12.1.md`。
- QEMU 7.2 的偶发段错误：cexrun 与 difftest 都有重试（最多 4 次），本次均未触发。
- `gates.py` 里 `forwarder_check` 等遗留函数未再使用，未删除。
- 待监督者审：`qcp_bits32` 原语、NEON shim 头文件树、`kundef` tactic（上一轮已列，未变）；C-017 等待 P-NaN 裁定。
