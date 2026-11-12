# 原件整核差分重放

入口为 `../cex/run.py`，C harness 为 `../cex/harness.c`。它通过 include 编译冻结原函数体，没有 intrinsic 替身。完整门禁始终调用正常重放路径，不使用 `--record`，封存的 `cex/expected.json` 保持不变。

在 pkg 目录执行 `python3 cex/run.py --jobs 32 --run-dir <空目录>`。该独立历史阶段成功返回 3（仅差分阶段完成）；整包成功由 `proof/check.py` 在其余 Coq、合同、调用者和 witness 检查均通过后签发。

101 个确定性用例包括 5 个反例、48 个几何零值正对照、48 个有限整数 packed4 差分用例。通道数覆盖 1/2/3/4/5/7/8/15/16/17/31/32/33/63/64/65，宽度 1/2/3，并含 offset、pixelstep、gap、zero sentinel；整行输出及 gap guard 逐比特比较封存记录。布局差异如实保留，不把差分不等当作等价成功。

编译使用 Zig 0.15.2、O2/static、ffp-contract=off、fno-fast-math；在 QEMU 7.2 和 11.1.3 下运行 NEON 及 RVV VLEN128/256/512。默认用户态 FP 环境与统一库的 RNE/FPCR 前提记录在 ledger。统一库身份、应用语义桥和整核合同另由 Coq 门禁检查。实际预处理单元的调用闭包审计确认，除了被完整重放的 kernel，没有额外带 C 函数体的辅助函数。
