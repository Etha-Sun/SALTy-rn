# f32-vlrelu E1 重放包

主结果是原版 NaN 位反例：batch=4、输入位 `ffc12345`、slope=0.25，NEON 输出 `ffc12345`，RVV 三种 VLEN 输出 `7fc00000`。冻结原件未修改。条件结果采用已批准的 C-017b 和 C-018；以运行目录的 status.json 为验收证据，不能仅凭本文件视为完成。

在配置好外部工具链的仓库中运行：

```
python3 proof/check.py --jobs 32 --run-dir /tmp/c27-fresh --repo /path/to/lean
```

run-dir 必须为空。仅完整门禁成功返回 0；front/proofs 分阶段成功返回 3。包可复制至其它目录，外部工具链位置通过 --repo 或 VEKTO_REPO 指定；版本和哈希由 ledger.json 校验。check.py 不执行 pin_package.py。

`spec.c` 调用独立证明的两个完整函数体，并要求输出等于同一精确 binary32 列表。三种配置固定为 RVV VLEN=128/256/512、SEW=32、LMUL=8。输入、输出和参数资源分离；NEON 末尾额外三格可读但无需初始化。C-017b 要求 slope、active 输入及其乘积无 NaN，包括未被符号选择采用的乘积；次正规数、无穷和带符号零仍在域内。计数取 size_t 的自然范围，并且为非零的四字节倍数。浮点环境为 AArch64 FPCR=0、RVV RNE/vstart=0，观察范围仅为输出值，不包括 flags/traps。

结论是 QCP C 模型及所钉住统一 intrinsic 合同下的条件部分正确性；不声称已验证编译器、硬件或端到端终止性。源到模型使用 vendored 规则工具，门禁检查函数体 token 不变和原件/改写版 native 差分。前置条件具体内存见证沿用 W02 的显式 slope 地址抽象 ps；它证明空间资源和数值条件可同时满足，不将 QCP 的不透明字段地址评估器解释为具体 ABI 定理。

L1 依据见 evidence/ 快照与 provenance.json：XNNPACK 的 microparams-init.c:664–672 直接复制 negative_slope，unary.c:394–404 检查参数对象存在。这些路径没有逐元素排除 NaN，因此没有把反例称为不可达；C-017b 来自本批已批准的 NaN 裁定。该快照不构成对所有调用路径的形式化分析。

证明复用 v1.7.4 统一库、c14 数组策略和内存桥、c28 乘法桥，以及 W02 的具体内存见证方法。新增本 kernel 的数值前缀/尾部引理、RVV 重叠末块资源证明、循环不变量、完整函数体证明和门禁。复用节省量未经受控测量。
