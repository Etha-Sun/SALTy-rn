# f32-vlrelu E1 重放包(去掉"无 NaN"条件版,nanfree-20261221)

主结果仍是原版不等价:batch=4、输入位 `ffc12345`、slope=0.25(`3e800000`),NEON 输出 `ffc12345`,RVV 三种 VLEN 输出 `7fc00000`(比特层面不同,双方都是 NaN)。冻结原件未修改。

**本版新增结果:** 去掉 C-017b。对任意 slope 和任意输入(含 NaN、Inf、带符号零、次正规数),NEON 与 RVV(VLEN 128/256/512)的每个输出 lane 在观察关系 R-000(数值相等,或两边都是 NaN)下相同。唯一保留的条件是 C-018(输入、参数单元、两个输出缓冲区互不重叠)以及长度、指针非空、缓冲区布局(NEON 尾部多读的 3 个格子可读但无需初始化)、`vsl_ok`。`spec.c` 里没有任何关于 NaN、有限值、符号的条件。

在配置好外部工具链的仓库中运行(完整门禁需 `flock` 串行):

```
python3 proof/check.py --jobs 32 --run-dir /tmp/c27-fresh --repo-root /path/to/lean
```

run-dir 必须为空。仅完整门禁成功返回 0;`--stage front/proofs` 分阶段成功返回 3。外部工具链位置通过 `--repo-root`(或 `VEKTO_REPO`)、`--arm-root`(zig、QEMU 11.1.3)、`--qemu72-dir`(QEMU 7.2)指定;版本和哈希由 `ledger.json` 校验。`check.py` 不执行 `pin_package.py`。

## 规格

`spec.c` 的 `equivalent` 依次调用独立证明的 `test_neon`、`test_rvv`(合同与证明函数体时用的合同逐字相同,门禁比较并做变异拒绝),再调用 C 函数 `compare_outputs`(`spec/compare.c`:`x[i]==y[i]` 或两边都是 NaN),后置条件为
`exists L R, __return == 1 && outputs_related(batch/4, L, R) && ... full(out_neon, n, L) * full(out_rvv, n, R)`,L、R 就是两个输出缓冲区的真实内容。

- RVV 一侧:后置条件是精确列表 `lrelu_values(c, X)`(lane 值 = `x<0 ? x*slope : x`,按符号位选择,未选中分支原样输出 x 的比特)。
- NEON 一侧:`vmulq_f32` 的合同是关系(NaN 结果不确定),后置条件 `exists L, lrelu_related(n, c, X, L)`:每个 lane 与 RVV 值 `nan_eqv`(比特相同或同为 NaN)。
- 桥接:`lrelu_related_outputs`(`spec/Neon.v`)把 `nan_eqv` 推成 `outputs_related`(`observed`:`fp32_eq` 或同为 NaN,即 R-000);`comparison_result_related` 推出比较器返回 1。
- RVV 尾部重叠写回:同一输出 lane 被写两次,两次的值都是 `lrelu_lane c (X[j])`(纯函数),因此一致;该点由 `rv_lrelu_block_slice` / `lrelu_prefix` 与重叠末块资源引理证明。

## 前提与观察范围

浮点环境:AArch64 FPCR=0(RN,FZ=DN=AH=0);RVV frm=RNE、vstart=0,SEW32、LMUL8,固定 VLEN=128/256/512(不声称任意硬件 VLEN)。观察范围仅输出值,不含 flags/traps。计数是非零的 `size_t` 四字节倍数。

## 非空性见证

`proof/witness.py`:七组前置条件各有一个具体内存见证(slope 单元地址沿用 W02 的显式抽象 `ps`)。**见证的输入含 NaN:slope = `0x7fc00001`(NaN),输入 lane = `0xffc12345`(负 NaN,走乘法分支)**;`kernel_pre_witness_has_nan` 校验这两个常数确为 NaN。

## 结论的范围

QCP C 模型与所钉住统一 intrinsic 合同下的部分正确性;不声称编译器、硬件或终止性的端到端正确性。源到模型用 vendored 规则工具,门禁检查函数体 token 不变和原件/改写版 native 差分(QEMU 7.2 与 11.1.3 两个版本都跑,输出须逐位一致)。

L1 依据见 `evidence/` 快照与 `provenance.json`:XNNPACK 的 `microparams-init.c:664–672` 直接复制 `negative_slope`,`unary.c:394–404` 检查参数对象存在,没有逐元素排除 NaN。反例保留为主结果。
