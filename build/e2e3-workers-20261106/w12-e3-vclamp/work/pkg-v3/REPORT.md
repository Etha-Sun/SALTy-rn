# W12 / E3-34 `{s8,u8}-vclamp` NEON ↔ AVX2：审计修补轮（pkg-v3）

## 结论
**完成：** `pkg-v3` 从空目录运行 `proof/check.py --jobs 32` rc=0，11 个门禁全部通过。 旧包（`work/` 根目录，已批准）未改动；本轮修补全部在 `work/pkg-v3/` 内完成。规格、证明、VC 数量与旧包相同，只改了下列条目。

## 本轮修改（仅限监督者列出的问题）
1. **`unaligned_store_u32/u16` 的证据改为执行原函数体**（最低要求 6）。
   - `contracts/difftest/avx/hw.c` 现在 `#include UNALIGNED_H`（即包内 `impl/unaligned.h`，与 `benchmark/XNNPACK/src/xnnpack/unaligned.h` 逐字节相同，`run.py` 先断言一致），在 24 字节哨兵填充缓冲区的偏移 0..8 处调用**原版** `unaligned_store_u32` / `unaligned_store_u16`，读回写入的 4 / 2 字节，与合同使用的 Coq 函数 `le_bytes_s/u`（`AvxModel.v`）比较；写入范围之外的字节有任何变化即 exit 5。旧的 `memcpy` 字节序检查已删除（`le_bytes_*` 键改名为 `unaligned_store_u{32,16}_{s,u}`）。
   - 每个键 2808 例，0 不一致（预跑 `logs/dt_avx_pre.log`；正式结果见 `status.json` 的 `original_body_difftest`）。
   - `check.py` 新增门禁：hw.c 含 `#include UNALIGNED_H`、没有重定义 `unaligned_*`、调用点存在；difftest 结果里的 `unaligned_h_sha256` 必须等于 XNNPACK 固定版本头文件与包内 `impl/unaligned.h` 的 sha256；ledger 里每个 `original_body` 条目对应的 4 个键都必须有用例且 0 不一致。
2. **Hsz 批准记入 ledger**：`ledger.json` 新增 `approvals`（Hsz：用户 2026-11-09 批准，标签 P-axiom2；`addr_of_arrow_field`：P-axiom），含一致性证明 `build/e2e3-workers-20261106/rechecks/axiom-consistency/Consistency.v`（相对仓库根）及其 sha256；`check.py` 的 identity 门禁重新核对该 sha256。`environment.x86` 文字与 `proof/assumptions-allowlist.txt` 的注释同步为"已批准"。另在 ledger 增加 `forbidden_axioms`（`addr_of_arrow_field_inv`）；allowlist 本来就不含它，`check.py` 另外对各 Final / MainResults 的 Print Assumptions 日志 grep 该名字。
3. **规则工具换成 v1.13.0 并钉死**（最低要求 5）：`tools-vendor/rvv_ptr_lower/` 为仓库当前版本的逐字节拷贝（`rvv_ptr_lower.py` sha256 `6c617159…d68d13`，`config.json` `40a20251…`），ledger 记 sha256 与版本 `rvv_ptr_lower 1.13.0`，`check.py` 在 lowering 前断言两者及 NEON r29off 配置的 sha256。v1.13.0 对四个 impl 的输出：`.normalized.c`、`qcp_x86_ptr_ops.h`、`.proto.h` 与 1.12.1 逐字节相同（因此 QCP goal 与全部证明不变）；仅 `*.normalization.json` / `*.lowering.json` 的元数据更新（`dev/relower.py` 里断言非 JSON 文件无漂移）。NEON 仍用 `tools-cfg/config-neon-r29off.json`（与仓库 NEON 配置只差 `enable_r29:false`；该配置的由来见旧报告待裁定项 4，本轮不扩大范围）。
4. **`check.py`**（最低要求 4）：删除 `--update-lowered`；`status.json` 新增 `command_line`（完整命令行）。

## 对其余最低要求的核对（未改动，仅复核）
- (1) 合同相等：`kernel_contracts_equal_bridge_contracts` 门禁比较的是"返回类型 + 函数名 + 形参 + `/*@ … */` 合同"整段文本，仅做空白归一化（`NORM`），相等才通过，不是子串检查。
- (2) 内禀差分测试在 `check.py` 里真跑（QEMU AArch64 / 本机 gcc），每次都从该次编译出的 `.vo` 重新生成 `Defs.v` 并 `Compute`，不比对旧输出。
- (3) 原版不等价：`difftest/run.py` 在原版四个内核上跑（QEMU aarch64 / 本机 AVX2），门禁要求 lo>hi 时 `a_ne_b > 0` 且 lo≤hi 时 `a_ne_b_with_lo_le_hi = 0`；Coq 层 `a_ne_b8s/u(_full)` 另保留。
- 其余（门禁数量、VC、策略引理）与旧包相同。

## B1 扫描
```
python3 <w18>/work/tools/scan_goal.py proof/lowered/qcp/*/*_goal.v
TOTAL: 1048 VCs, 19806 LHS atoms examined, 0 VCs with duplicate-address LHS in 12 files
```

## 最终命令
```
cd work/pkg-v3
python3 proof/check.py --jobs 32 --run-dir work/tmp/runV3      # rc=0，运行前目录不存在
```
- 日志 `work/logs/check_v3.log`，状态 `work/logs/final_status_v3.json`（= `tmp/runV3/status.json`，`passed: true`，`command_line` 记录完整命令行，无任何 `--update*` 开关）。`proof/check.py` sha256 `a5f6db08…58ff`。
- 826 条 VC、134 个 Coq 模块从零编译；主结果 6 个引理 `Print Assumptions` 为空（Closed under the global context）；各 Final 的公理均在 allowlist 内，未出现 `addr_of_arrow_field_inv`。
- 内禀差分：NEON（QEMU AArch64）104000 例，AVX（本机 gcc）81536 例，0 不一致；其中原函数体差分 `unaligned_store_u{32,16}_{s,u}` 各 2808 例，0 不一致。内核差分：s8 `a_ne_b`=2709、u8 6411，`a_ne_b_with_lo_le_hi`=0。
- 工具 `rvv_ptr_lower 1.13.0`（sha256 `6c617159…`，已钉死）。子进程累计 32811 s；无 OOM；结束后 `pgrep coqc|qcp` 为 0。
- 重试：差分测试先在旧包编译产物上预跑一次（`logs/dt_avx_pre.log`），hw.c 首版把宽度/符号标志的字符串下标写错（`fn[18]`/`fn[21]`，应为 `fn[17]`/`fn[20]`），手工小例发现后已修，正式运行一次通过。

## 未改动的旧待裁定项（范围外）
NEON frontend 与 `config-neon-xc.json` 的差异、`qcp_copy_*`/`qcp_assert` 合同库处理、`QCP_XC_DISTINCT` 展开为 `((void)0)` 的说明，沿用旧 `REPORT.md`。
