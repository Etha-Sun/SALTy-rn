# E1 f32-vdiv

冻结 A/Bopt 位于 impl；两端生产源码未修改。原版在 NaN payload 上逐位不等价，最小执行输入为 batch=4、A[0]=0x7fc01234、B[0]=1.0，NEON 保留 payload，RVV 返回 canonical NaN。

证明目标（无 NaN 条件版，2026-12-21）：不含任何 NaN/有限值/非零除数条件（已去掉 C-017b），NaN、Inf、0/0、Inf/Inf、x/0 均在输入域内；仅保留 C-018（输入输出不重叠）以及长度、指针非空、缓冲区布局（含 n+3 尾部可读格子）和 vsl_ok。VLEN128/256/512 的整核 C 层部分正确性与共同输出规格：NEON 输出 L 与 RVV 输出 R 满足原观察关系（数值相等，或两边都是 NaN）。NEON 侧后置条件为 div_related（逐 lane 与精确的 RVV 商 nan_eqv），RVV 侧仍为精确列表 div_values。分离逻辑规格沿用旧 f32-vdiv 的四个缓冲区两两分离形态；未覆盖两个输入相互别名。输入各 n+3 个已定义可读 cell，输出 n 个；binary32 RNE、FPCR=0、frm=RNE，不观察 fflags，不声称终止性和编译器/ISA 精化证明。

依赖统一库 v1.7.4，副本保持原字节；MANIFEST-v174.json、SHA256SUMS-v174 及文件哈希钉在 ledger。规则工具整体 vendor 于 tools-vendor，原版经规则工具 lowering；只添加证明注释。外部已配置 QCP/Coq、Zig/QEMU 的哈希见 ledger。

完整验收入口：

```
python3 proof/check.py --jobs 32 --run-dir <empty-directory> --repo-root <configured-repository>
```

开发用 `--jobs 8 --development`；`--models-only`、`--generate-only` 均只运行阶段，返回 3。最终状态仅以新的完整 status.json 为准，不继承参考包或历史记录的成功结论。不得用阶段运行或历史快照替代新的完整验收。

复用 c19/c14 的内存引理、策略、比较器和门禁结构；除法桥接使用统一库的确定性 NEON FDIV 与 RVV 模型，未使用加法交换律或旧私有 intrinsic 合同。
