# c07 argmaxpool 完整证明包

主结果是原版 NEON A 与优化版 RVV Bopt 不等价。包中保留 NaN/符号零选择差异和 K=2^31+1 计数差异的实际 C/QEMU 反例，并验证修复变体 A_fixed/Bopt_fixed 的共同位级输出、索引和内存 frame 合同。

从本目录运行，输出目录必须为空：

```sh
python3 proof/check.py --jobs 32 --run-dir /绝对路径/新的空目录
```

完整门禁会重新生成并证明 A_fixed 的 375 个 C 验证字段，以及 Bopt_fixed 在 VLEN128/256/512 下各 164 个字段；通过完整 `VC_Correct` 模块签名检查，并隔离审计所有实际字段、内存策略及非空见证的假设。仅允许 STANDARD 白名单，禁止 `addr_of_arrow_field_inv`。任何失败均不能返回整核成功。

门禁还会执行源文件/工具/库校验、共享合同逐字比较和变异对照、完整 B1 扫描、原版反例、实际 lowered/native 内核差分，以及实际使用的 17 个 NEON 与 8 个 RVV 具名模型的原生差分和重新生成的 Coq 数据核对。原生测试覆盖 O0/O2 和 RVV 三种 VLEN；所有测试缓冲区均完整初始化。

统一库钉住 intrinsics-v1.5，manifest SHA256 为 `8111d738d3819001ff6db03d4157f75f34eaafdd174c3263d1dc4e79e78a99ad`。合同、类型和库策略保持库原文。工具生成的 `qcp_copy_*` 使用已审阅的无函数体库合同；原生测试直接 include 并执行生成头中的实际 copy 体，同时检查实际调用、无重定义及负向变异。**copy 辅助的忠实性来自差分测试，不是证明**。

共同合同见 `spec.c`；模型及证明见 `spec/`、`proof/`。全局输入、指针表、输出和索引分离采用 C-018；输入行可以在同一输入快照内别名。Some/None 保留已知 cell 和未初始化 padding 的区别；不要求 INT_MAX 上界、排除 NaN、通道整除或 padding 初始化。具体 XNNPACK 调用前提、修复变体与重试记录见工作目录 `REPORT.md`。

以本次空目录运行的 `status.json` 为准：完整成功须同时满足 `rc=0`、`passed=true`、`partial=false` 和 `proof_complete=true`。
