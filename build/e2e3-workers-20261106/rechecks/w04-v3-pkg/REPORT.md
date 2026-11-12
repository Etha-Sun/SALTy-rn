# W04 报告（审计修补轮 v3）：E3-33 s8-rmax（NEON u32-acc2 ↔ RVV u8v）

## 结论

**完成。** 在新目录 `work/pkg-v3/` 里按 11-09 审计要求修补两项，`proof/check.py --jobs 32` 从空目录运行 rc = 0，11 个门禁全部通过。旧包（`work/` 下原有内容）原样保留。

- 修正变体 V-006 与原版 NEON A 的整数精确等价（VLEN 128/256/512）的证明未改动，只是重新从空目录全量重跑通过。
- 原版 B 与原版 A 不等价（XN-003）。现在由门禁在原版内核上实际跑出（QEMU），不再只是日志。

## 修补项

1. **原版反例进门禁**（`original_counterexample`；`proof/lib/cexgate.py`、`proof/cex/harness.c`，仿 W17 的 `cexgate.py`）：
   - 先断言 `impl/` 的三个文件与固定版本 XNNPACK `867d5a34` 逐字节相同；用 zig cc 分别为 aarch64（原版 A）和 riscv64（原版 B、V-006）编译同一个 harness，在 `qemu-aarch64-static` 与 `qemu-riscv64-static -cpu rv64,v=true,vlen=V,vext_spec=v1.0,rvv_ta_all_1s=…` 上运行，**逐行比较 A 的实际输出与 B 的实际输出**（标量参考值只作健全性检查：原版 A 对参考 8439 例 0 不一致）。
   - 8439 个输入（batch 含 k·VLMAX+r，输入含 -128…127 的模式与 3000 个随机例）。结果（`status.json: cex`）：

     | VLEN | 原版 B，ta_all_1s=true：A≠B 的例数 | 原版 B，ta_all_1s=false | V-006，两种设置 |
     |---|---|---|---|
     | 128 | 1155 | 0 | 0 / 0 |
     | 256 | 928 | 0 | 0 / 0 |
     | 512 | 575 | 0 | 0 / 0 |

   - 命名反例（门禁断言）：batch = VLEN+1（129 / 257 / 513），输入全为 -128，Init = -128：A = -128，原版 B = -1。
   - 门禁要求：ta_all_1s=true 时原版 B 与 A 至少一处不同且命名反例成立；ta_all_1s=false 时原版 B 与 A 全部一致（说明分歧只出现在允许写全 1 的合法尾部不可知实现上）；V-006 在两种设置下全部一致。QEMU 无重试（`qemu_retries` 为空）。
   - L1 结论不变：XNNPACK 对该输入无限制，这是 B 的真缺陷，没有加输入条件（`ledger.json: conditions = []`）。
2. **`spec.c` 第一行**：由 "both unmodified in impl/" 改为说明 A 是原版、B 是 `variants/s8-rmax-rvv-u8v.fixed.c`（V-006），原版 B 不等价（XN-003）并由门禁复现。只改注释，`equivalent` 的合同和函数体未动（`bridge` 单元从 `int equivalent(` 起取文本，不含该注释）。spec.c sha256 `78eeaac2…`。

## 其他与审计最低要求相关的改动

- **规则工具换为仓库 v1.14.0**（`rvv_ptr_lower.py` sha256 `6c77a19e228a2aa81c48b4f7a8b389049a0a22391b25d9390ef63ff90e5fedd3`），vendored 在 `tools-vendor/`，哈希和 tree 哈希记在 `ledger.json`，lowering 门禁校验。重新生成三个输入（rvv-orig、rvv-fixed、neon）与 v1.6 输出相比**只有版本号字符串不同**（`diff -r`，7 个文件各 1 行），所以没有重证；QCP 仍然重新生成所有 goal 并与 `proof/lowered/` 逐字节比对，全部相同。
- **移除 `--update-lowered`**（以及它在 `check.py` 里的两处分支）；`status.json` 新增 `command_line`，记录完整命令行。
- 门禁最低要求核对：合同等价（NEON/RVV kernel 与 bridge.c 合同逐字比较，含函数名与签名）与 intrinsic 差分测试重跑沿用旧包已有的门禁，本轮没有改动；差分测试这次仍在 check.py 中从硬件重新运行并重新生成 Coq 数据（16752 例，0 不一致）；`ledger.json` 另记 `proof/cex/harness.c`、`proof/lib/cexgate.py` 的 sha256。
- **B1 扫描**：`scan_goal.py`（`build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py`）在 `pkg-v3/proof/lowered` 全部 44 个 goal 文件上：`TOTAL: 891 VCs, 13636 LHS atoms examined, 0 VCs with duplicate-address LHS`（`logs/run_v3_final/b1-scan.txt`）。

## 最终命令、退出码、日志

```
cd /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w04-e3-s8rmax/work/pkg-v3
/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir ../scratch/runs/v3_b   # 空目录；经 dev/runcheck_v3.sh b
```

- 退出码 **0**。运行目录 `scratch/runs/v3_b/`（96 个本地 Coq 模块全部新编译，无 OOM）；控制台日志 `logs/check_v3_b.log`；证据副本 `logs/run_v3_final/`（`status.json`、`FinalCheck.v`、`Witness.v`、各步骤日志、`cex/*.out`、`difftest/summary.json`）。
- 门禁：`identity`、`lowering`、`units`、`qcp_goals_match_lowered`、`compile`、`final_check_modules`、`print_assumptions`、`nonemptiness_witness`、`intrinsic_difftest`、`original_counterexample`、`call_closure` 全部 true。
- Print Assumptions：1012 个证明义务，用到的 15 个公理都在 `proof/assumptions-allowlist.txt`（与旧包相同；没有 `addr_of_arrow_field_inv`；没有新增 Axiom）。
- 最重的步骤：`RmaxNeon-kernel_checked` 1670 s，`vmaxq_s8` 782 s，`vpmax_s8` 591 s，`FinalCheck` 579 s（机器负载高）。

## 重试记录

- 第一次整核运行（`logs/check_v3_a.log`，`scratch/runs/v3_a`）被我用了 Bash 默认 10 分钟的后台时限，在编译中途被杀（不是验证失败）；确认没有残留 coqc 后，用 2 小时时限重跑（`v3_b`），一次通过。
- 在整核运行之前单独跑过 `cexgate`（`dev/cextest.py`）一次，通过。

## 仍需监督者审核（沿用旧包，未改动）

1. RVV 尾部不可知的存在量词（`qcp_p_vle8_v_i8m8`、`qcp_p_vle8_v_i8m1`、`qcp_p_vredmax` 的 `exists T`）与关系 `vsetvl_rel`。
2. `qcp_p_vmax_vv_i8m8_tu` 要求 `qcp_a0 == qcp_a1`（已批准的别名合同）。
3. V-006 作为 L1 候选；XN-003 是否上报，同族 kernel（`s8-rmin-rvv-u8v`、`u8-rmax/rmin-rvv`、`f32-rmax/rmin-rvv`）本任务未查。
4. 只证部分正确性，无终止性定理。

## 修改清单（相对旧包）

`spec.c`（第一行注释）；`proof/check.py`（新门禁、去 `--update-lowered`、`command_line`）；`proof/lib/cexgate.py`、`proof/cex/harness.c`（新）；`tools-vendor/`（v1.14）；`proof/lowered/{rvv-orig,rvv-fixed,neon}/`（仅版本号）；`ledger.json`（工具版本与哈希、新文件哈希、V-006 说明与 limits 里改为指向门禁）；`README.md`。`proof/coq/`、`proof/c/`、`proof/bridge/`、`proof/units/`、`shim/`、`impl/`、`variants/`、白名单未改。`dev/mkledger.py`、`dev/ledger_static.json` 为生成 `ledger.json` 的脚本。`cex/` 下的旧脚本只是历史遗留，不属于证据。
