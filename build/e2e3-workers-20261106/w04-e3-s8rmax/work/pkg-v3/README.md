# s8-rmax：NEON u32-acc2（A）↔ RVV u8v（B）整数精确等价包（v2 结构，审计修补版 v3）

本目录是 11-09 审计后的修补版，旧包（上一级目录 `work/` 的 `proof/` 等）原样保留作为历史记录。相对旧包的变化：规则工具换为 v1.14（vendored，sha256 钉在 `ledger.json`）；新增门禁 `original_counterexample`（`proof/lib/cexgate.py`、`proof/cex/harness.c`：在 QEMU 上用原版 A 的真实输出对照原版 B）；`spec.c` 第一行注释改为说明 B 是修复版 V-006；移除 `check.py` 的 `--update-lowered` 开关，`status.json` 记录完整命令行。

## 入口

```
/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 proof/check.py --jobs 32 --run-dir <空目录>
```

只有这个命令在空目录下退出码为 0 才算通过。当前状态见 `REPORT.md`。

## 目录

| 路径 | 内容 |
|---|---|
| `impl/` | XNNPACK `867d5a34` 的原版源文件（逐字节），sha256 记在 `ledger.json` |
| `variants/` | V-006：B 的一行补丁（`__riscv_vmax` → `__riscv_vmax_vv_i8m8_tu`）。原版 B 与 A 不等价（XNN-003），V-006 是 L1 候选 |
| `spec.c` | 只含 `equivalent`：输入域、`outputs_related` 的调用、两侧调用 |
| `spec/observation.v` | 观察关系：`outputs_related x y := x = y`（整数精确） |
| `proof/bridge/` | 两侧合同、比较器 `compare_outputs`、`equivalent` 的证明 |
| `proof/lowered/` | 规则工具 `rvv_ptr_lower` 的输出，以及 QCP 生成的 `*_goal.v`（每次重新生成并逐字节比对） |
| `proof/coq/`、`proof/c/` | 各单元的证明脚本、strategy |
| `shim/` | 内建合同：RVV（按 VLEN 实例化 `@N@`/`@N8@`）与 NEON（`shim/neon/units/*.c`，每个单元一个函数体） |
| `proof/witness/NonEmpty.v` | 非空性见证（具体输入满足 `equivalent` 的前置条件） |
| `proof/assumptions-allowlist.txt` | `Print Assumptions` 白名单 |
| `ledger.json` | 环境前提、条件、来源 hash、变体、工具 hash |
| `proof/cex/`、`proof/lib/cexgate.py` | 原版反例的 QEMU 复现（门禁 `original_counterexample`） |
| `dev/`、`cex/` | 生成 ledger 的脚本、旧的单点反例脚本（不属于证据；证据是门禁） |

## 内建合同的约定

- 合同是**受信任的 ISA 模型**。按用户 11-07 的决定，intrinsic 不要求函数体：门禁要求的是每个 ISA 一个共享合同库（路径与 sha256 记在 `ledger.json: intrinsic_contract_libraries`）、函数式合同（输出 lane = 具名 Coq 函数作用于输入 lane），以及对真实指令的差分测试（`proof/difftest/*.c`、`proof/lib/difftest.py`，门禁 `intrinsic_difftest`，QEMU aarch64 / riscv64；这是忠实性证据，不是证明）。已有的 shim 函数体（QCP 证明、无公理）保留，调用闭包门禁仍然检查它们，但不再是要求。
- **`qcp_p_vmax_vv_i8m8_tu` 是一个别名实例**：其合同要求 `qcp_a0 == qcp_a1`（`vd` 与 `vs1` 是同一个向量对象）。这是因为 `rvv_ptr_lower` v1.4 不复制重复的只读向量实参；kernel 里恰好只以 `vmax = vmax_tu(vmax, vmax, vinput, vl)` 的形式调用它，因此该实例足够。函数体已证明（不是公理）；R20 合并后可改为一般合同。
- RVV：向量用数组字段表示，`vsetvl` 为 RVV 1.0 三段非确定模型，尾部 lane 取任意值；VLEN 128/256/512 各检查一次。
- NEON：`int8x16_t` 是 16 个 `int8_t` 字段 `s0..s15` 的 struct；`int8x8_t` 是 `uint64`（lane k = 第 k 字节，`lane8`/`pack8` 为 Z 上的 Horner 表示）。每个 NEON 内建（`vld1q_s8`、`vmaxq_s8`、`vpmax_s8`、`vget_low_s8`/`vget_high_s8`、`vdupq_n_s8`、`vget_lane_s8`）都有 C 函数体和证明，辅助单元 `qcp_*` 在 `shim/neon/units/`。
- `shim/neon/decls.h` 里的声明与各单元合同的一致性由 `gates.check_neon_contracts` 检查。
