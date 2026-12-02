# E1 f32-vmax：原版反例与 C-017 条件结果

主结果是冻结原版 NEON A 与最终优化 RVV Bopt 不等价：单侧 NaN 输入下，NEON 返回 NaN，RVV 返回另一侧数值。没有修改或修复 kernel。

条件规格在 `spec.c`，独立实现与原 harness 在 `impl/`，数学模型和证明生成器在 `proof/`。采用已批准 C-017（活动输入无 NaN）与 C-018，并保留旧二元规格的两个输入彼此分离形状；不覆盖输入别名调用。每个输入有 n 个定义 float 和后随 3 个可读、可未定义的填充 float。允许 Inf、正负零、非规格数。输出观察为数值相等或双方 NaN，条件域内实际证明两个输出列表精确相等。

固定 VLEN128/256/512、SEW32、LMUL8。vsetvl 的合法确定性函数被全称量化，不是新增公理。保证为共享 intrinsic 合同下的模块化 C/QCP 部分正确性，不包括 ISA/编译器精化、FP flags/traps 或完整终止性。

依赖已配置的 QCP 2.1.4 / Coq 8.20.1 / Zig / QEMU 及只读 `intrinsics-v1.7.3`。`ledger.json` 钉住原版 git blob、包内工具整体、共享库 MANIFEST 和依赖、实际外部工具。规则工具只使用 `tools-vendor/` 内的副本。未使用旧包的 intrinsic 合同。

从本目录复跑，run 目录必须为空：

```sh
export VEKTO_ROOT=/path/to/configured/repository
python3 proof/check.py --jobs 32 --run-dir /path/to/empty-run
```

开发允许 `--jobs 8`；最终验收用 32。QCP 64 GiB、coqc 32 GiB，进程均有外层有限时限。资源记录使用 Python resource，不依赖 `/usr/bin/time`。交付包可单独复制；运行目录及 `work/impl` 不是复跑输入。

门禁重新执行原版 C/QEMU NaN 反例、原版与规则工具生成体的差分及公共比较器负控制；编译显式 `-UNDEBUG -fno-fast-math -ffp-contract=off`。随后验证 intrinsic 合同和调用者合同逐字相等及变异负控制，重新生成 QCP 目标，检查重复地址左侧，编译全部实现、比较器和调用者 VC，落实完整 VC_Correct 接口，并检查 Print Assumptions 白名单。它不导入 QCP 的 Admitted 模板。未完成必须返回非零并标 partial，不能把辅助引理通过当整核通过。

结果与限制见外层 `REPORT.md` 及监督者归档的完整 `status.json`。本包的输入条件、观察和证明范围以 `spec.c` 与 `ledger.json` 为准。
