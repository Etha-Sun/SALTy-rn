# W17 v3 修补轮报告（2026-11-09 审计后）

## 结论

**完成。** 按审计要求修了唯一列出的问题：5 个包的 `spec.c` 首部注释不再写 "both unmodified"，改为写明 B 是 `_tu` 修复版、原版 B 与 A 不等价。五个包都在新目录 `work/pkg-v3/` 里从空目录重跑，`check.py --jobs 32 --run-dir <空目录>` 全部 rc=0，12 道门禁全部通过。旧包 `work/pkgs/` 原样保留，没有改动。规格含义没有改变。

## 修改

1. **`spec.c` 注释**（只改注释；生成器是 `pkg-v3/lib/engine/bridgegen.py::spec_c`）：
   - 第 1 行起：`A = impl/<k>-neon-u32-acc2.c (NEON, unmodified); B = variants/<k>-rvv-u8v.tu.c (RVV): the tail-undisturbed (_tu) FIX of impl/<k>-rvv-u8v.c, NOT the original. The original B is NOT equivalent to A (see ledger.json, gate original_counterexample); ...`
   - 原来的 "A, B bodies: unmodified kernels" 一句也有同样的误导，一并改成 "A = the unmodified NEON kernel, B = the tail-undisturbed variant (not the original B)"。
   - 新的 `spec.c` sha256 前缀：s8-rmin `076825f6…`，s8-rminmax `00463088…`，u8-rmin `e16f0ed8…`，u8-rmax `dbb095bc…`，u8-rminmax `8cabf575…`。每次运行的完整 sha 写在 `status.json` 的 `spec_sha256`，门禁会校验存档的 `spec.c` 与重新生成的完全相同。
2. **工具升级到 v1.14.0**（监督者 10:55Z 补充）：把仓库 `tools/rvv_ptr_lower` 整个目录复制到 `pkg-v3/tools-vendor/root/tools/rvv_ptr_lower/`，`rvv_ptr_lower.py` sha256 `6c77a19e228a2aa81c48b4f7a8b389049a0a22391b25d9390ef63ff90e5fedd3`（与 TOOLS-114-READY.md 一致）。这个 sha256 和 `config.json` 的 sha256 都写进每个包的 `ledger.json`，引擎会校验（`config.json` 的校验是这次新增的）。
   - 重新生成后，与旧包相比，lowered 输出只有版本号字符串不同（`1.10.0` → `1.14.0`，涉及 `*.json` 和 `qcp_rvv_ptr_ops*.h` 头注释）。被证程序（`*.normalized.c`、`*.lowered.c`）、QCP goal、`proof/coq`、`proof/bridge`、`proof/witness` 都与旧包逐字节相同，按监督者说明不需重证，但最终运行仍然是从零重证。
3. **`status.json` 记录完整命令行**（新增字段 `command_line`）。最终运行都不带 `--update`。
4. 新增了 `pkg-v3/dev/{gonu,waitrc}.sh`（运行辅助脚本）。`dev/mkledger.py` 更新了工具版本说明。

## 最终命令、退出码、运行目录

命令（每个包一次，不带 `--update`，由 `dev/go.sh` 包一层 `timeout 7200`）：

`env-exec.sh python3 pkg-v3/pkgs/<k>/proof/check.py --jobs 32 --run-dir pkg-v3/scratch/run/<k>-10`

| 包 | rc | 本地编译模块数 | 证明义务数 | 原版 ta=1 时 A≠B 用例数 128/256/512 | 日志 |
|---|---|---|---|---|---|
| s8-rmin | 0 | 123 | 279 | 1695 / 1352 / 854 | `pkg-v3/logs/check-s8-rmin-10.log` |
| s8-rminmax | 0 | 155 | 350 | 2601 / 2109 / 1354 | `pkg-v3/logs/check-s8-rminmax-10.log` |
| u8-rmin | 0 | 123 | 279 | 902 / 741 / 489 | `pkg-v3/logs/check-u8-rmin-10.log` |
| u8-rmax | 0 | 123 | 279 | 3399 / 2661 / 1498 | `pkg-v3/logs/check-u8-rmax-10.log` |
| u8-rminmax | 0 | 155 | 350 | 4163 / 3308 / 1952 | `pkg-v3/logs/check-u8-rminmax-10.log` |

- 原版 B 在 `ta_all_1s=false` 下 A≠B 为 0；`_tu` 修复版在两种设置、三种 VLEN 下均为 0（与旧包相同）。
- 运行目录 `pkg-v3/scratch/run/<k>-10/`，`status.json` 里有各门禁、完整命令行、调用闭包、Print Assumptions 汇总、difftest 覆盖、反例结果。汇总：`python3 pkg-v3/dev/summarize.py 10`。
- 先做过一轮 `--update` 运行（`scratch/run/<k>-1`）来生成存档的 lowered 文件和 `spec.c`。这一轮**不作为通过证据**。

## 门禁最低要求六条的对照（COMMON-RULES 11-09）

1. 合同相等：units 门禁用 `gates.contract` 比较 kernel 单元与 `bridge.c` 里的合同（带函数名、签名，仅归一化空白），两侧是同一份文本；已有，未改。
2. difftest 真重跑：每次运行重新生成 Coq 数据文件并对 QEMU 重跑（`difftest_*` 日志），不比对旧输出。已有，未改。
3. "原版不等价"由门禁在原版 kernel 上实跑：`original_counterexample` 门禁每次重新编译原版并用 QEMU 重跑，C 级复现。已有，未改。
4. 无 `--update`，并记录命令行：本轮新增了命令行记录。
5. 规则工具：用仓库批准的 v1.14.0，放进包内并钉 sha256（见上）。
6. 有 C 函数体的辅助函数当合同用：本包的 intrinsic 都是纯合同（无 C 体），没有此类辅助函数。
7. B1 扫描：`python3 w18-qcp-byvalue-audit/work/tools/scan_goal.py --list pkg-v3/pkgs/*/proof/lowered`（日志 `pkg-v3/logs/b1-scan.log`）：40 个 goal 文件，1976 个 VC，检查了 42333 个 LHS 点对点原子，**0 个 VC 在同一地址出现重复**。扫描只覆盖 `|->`/`|->_`/`UndefStructPred` 原子，数组和自定义谓词不检查（这是扫描工具自述的限制）。

## 未改动、需要监督者知道的事项

- 本包的 NEON 单元不是按 11-08 的 "`--isa neon --preprocessed --config config-neon-xc.json`" 方式生成的，而是沿用 intrinsic 合同库 + 规则工具的 R23/R15 归一化。理由是它没有按值结构体的堆写出参，B1 扫描 0 命中。如果监督者要求统一改成 X-C 方式，那是改单元生成方式，超出本轮范围，需另行指示；我没有擅自改。
- 其余待审核项同 `work/REPORT.md`：`_tu` 变体是 L1 候选、RVV 合同里 tail 位置的存在量词、反例是 QEMU 证据而非 Coq 定理。
- 没有新增条件，没有新增公理（Print Assumptions 仍是原来的 15 个白名单公理）。
