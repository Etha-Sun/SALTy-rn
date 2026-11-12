# W08 v3 修补报告（监督者 2026-11-09 审计后的修补轮，含 16:10Z 补充的"门禁最低要求"）

## 结论
**完成：** 新目录 `work/pkg-v3/`（旧包 `work/` 原样保留）。把 `pkg-v3` 逐字复制到不同深度的目录 `work/depthtest/a/b/c`（`diff -r` 无差异，无符号链接），从空运行目录 `runs-v3/depth3` 运行 `proof/check.py --jobs 32`：**rc=0、`passed=true`，11 道门禁全部通过**（identity、lowering、units、**contract_equality（新）**、qcp_goals_match_lowered、compile、final_check_modules、print_assumptions、nonemptiness_witness、intrinsic_difftest、call_closure），769 条义务的 `Print Assumptions` 只含白名单公理，编译 64 个模块。证明、规格含义均未改。HVX 仍未做（范围外）。
说明：交付的是 `pkg-v3`；通过检验的是它的深度不同的逐字拷贝（因一次完整运行 >1.5 小时，且同时跑两份会拖慢并超过后台 2 小时时限，所以只完整跑了拷贝一份；两者内容完全相同）。

## 最终命令、退出码
- `work/scratch/runcheck-v3b.sh <work>/depthtest/a/b/c depth3`，即在该目录下 `env-exec.sh python3 proof/check.py --jobs 32 --run-dir <work>/runs-v3/depth3`（空目录，timeout 14400）。日志 `work/logs/check-v3-depth3.log`（末行 `rc=0`），状态 `work/runs-v3/depth3/status.json`，其中 `command_line` 记录了完整命令行（无 `--update*`），`difftest.qemu_signal_retries = []`。
- 无残留 coqc/qcp。

## 本轮修改（相对第一轮 v3）
1. **删除 `--update-lowered`**（第一轮已做）；`status.json` 新增 `command_line`；规则工具换为仓库 v1.14.0，sha256 `6c77a19e…fedd3`（`config.json` `40a20251…ab69`），lowered 输出与 v1.10.0 只差版本号。
2. **合同逐字相等（第 1 条，新）：** `proof/lib/contract_eq.py`（参照 w22）。`check.py` 对 RVV VLEN 128/256/512 和 SSE 四个 kernel 单元的 **QCP 输入**（`gcc -E` 之后、QCP 之前），逐一比较"证明函数体的单元里的合同"与 `proof/bridge/bridge.c`、桥/规格单元里的合同：返回类型、函数名、参数表、With/Require/Ensure，仅规范化空白；唯一例外是 kernel 单元的参数 `restrict`（桥里没有，前端有；已断言注释体内无 `restrict`）；终止符：kernel 为 `{`，桥为 `;`。变异自测：每个 kernel 两侧各 9 个单字符/单记号改动（数字、`<=`、`&&`、函数名、参数名、`const`、With 变量、Ensure 函数名、`@pre`），共 18 个，全部被拒绝；空白变体被接受。`status.json: contract_equality` 记录两个 kernel 各 18 条、合同长度 1052/1053 字符。作为独立验证，另用 `scratch/ctest-v3.py` 在先前运行的 QCP 输入上跑过，并手工把 `channels % 4` 改成 `% 5`，被拒绝。
3. **差分（第 2 条）：** 已由 `check.py` 重跑（RVV 在 QEMU 7.2、SSE 在 gcc 本机），保持。**新增：** `proof/lib/rvv_difftest.py` 的 QEMU 运行若被信号杀死（`qemu-riscv64-static` 7.2 的偶发段错误；一次完整运行在第一次 VLEN 128 运行时 rc=-11，同一二进制重跑 24 次全部正常），最多重试 3 次并记入 `difftest.qemu_signal_retries`；正常退出的运行不重试，答案不一致不重试。**此项为新增行为，请监督者审核**；最终运行的重试记录为空。`ledger.json` 已重新生成（含该文件新 sha256 与 `v3_changes`）。
4. **原版反例（第 3 条）：** `status.json: inequivalence_of_original_kernels = "not applicable: no inequivalence …"`。
5. **部分运行（第 4 条）：** `check.py` 只有 `--jobs` 与 `--run-dir`，无 `--stop-after/--only/--update*`；`status.json: partial_run_switches` 写明。
6. **辅助函数（第 6 条）：** 门禁检查 `shim/rvv/decls.h.in`、`shim/x86/decls.h` 无 C 函数体（只有声明），故没有带函数体的辅助函数被当合同用；`status.json: contract_helper_functions_with_c_body` 写"不适用"。
7. **换目录（第 6 条/测试）：** 删除 `tools-vendor/root` 下 4 个深度相关的符号链接（`research`、`benchmark`、`build`、`third_party`，在 `pkg-v3` 下本来就已悬空）；`check.py` 显式设置 `RVV_PTR_LOWER_REPO=<repo root>`（向上找 `tools/rvv_ptr_lower`），规则工具的相对路径全部由它解析。深度不同的目录实测 rc=0。

## B1 扫描
`scan_goal.py --list proof/lowered`（lowered 文件自第一轮后未变）：8 个文件、1178 个 VC、8821 个 LHS 原子，0 个重复地址；日志 `logs/b1-scan-v3.log`。

## 运行与重试记录（均已归档，不算结果）
- `runs-v3/full1`：约 2 小时处被后台时限杀掉；`full2`：通过（第一轮 v3，尚无新门禁）。
- `full3`：新合同门禁在 SSE 单元源文本上失败（签名与合同间有 `XNN_OOB_READS` 宏，未展开）→ 改为比较 `gcc -E` 之后的 QCP 输入，并把 `gcc -E` 提前到 QCP 之前。
- `full4`：被 2 小时后台时限杀掉；`depth1`：我在它仍在运行时误把其运行目录改名，使它在差分阶段失败（我的操作失误，非包问题）；`depth2`：RVV 差分的 QEMU 7.2 偶发段错误（见上），其余所有门禁已通过；`depth3`：通过。
- 另：同时并行跑两份会互相拖慢，之后改为一次只跑一份。
- 包目录里 `.claude/` 是运行环境自动生成的目录，不属于包内容。
