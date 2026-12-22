# E1 c19：f32-vadd（去掉“无 NaN”条件版，nanfree-20261221）

冻结原版 A 与最终优化 Bopt，不修改两侧源码。A/Bopt 的 Git blob 与来源提交见 ledger.json。

原版逐位不等（门禁仍在原版 kernel 上经 QEMU 重放）：`0x7fc01234 + 0x3f800000` 在 NEON 得 `0x7fc01234`，在 RVV 得 `0x7fc00000`。它属于 NaN 位差异；在旧包“双方 NaN 视为相同”的观察关系下，此例不构成反例。没有声称这是偏离 XNNPACK 参考语义的独立 bug，也没有做修复变体。

本版**没有任何关于浮点值的条件**（已去掉 [VEKTO-C-017b]）：输入可以含任意 NaN（任意 payload、sNaN）、±Inf、±0、次正规数，加法可以产生 Inf+(-Inf) 之类的无效运算。spec.c 的 `add_len_ok` 只规定长度/布局：输入各有 n+3 个可读 float，输出各有 n 个可写 float；条件只剩 [VEKTO-C-018]（两个输入与两个输出缓冲区两两分离）。观察关系保持原包定义：数值相等，或两边都是 NaN。

后置条件写成 `exists L R, __return == 1 && outputs_related(n, L, R) && full(out_neon, n, L) * full(out_rvv, n, R)`，L、R 就是两个输出缓冲区的真实内容。RVV 一侧证明 R 恰为精确列表 `add_values`；NEON 一侧证明 `add_related`：L 的每个 lane 与 `rv_fadd` 在 `nan_eqv`（比特相同或同为 NaN）意义下相等，覆盖 NEON 两种操作数顺序；再由引理推出观察关系。`compare_outputs` 仍真实调用并证明返回 1。非空性见证（proof/coq/Witness.v）取 `0x7fc01234 + 1.0`：NEON 得 0x7fc01234，RVV 得 0x7fc00000，比特不同但相关。帧规则保留未写内存。

证明范围是统一 intrinsic C 合同下的整核部分正确性及等价性（不再有 NaN 限制），固定 LP64、小端、binary32 RNE，NEON FPCR.FZ=DN=AH=0，RVV frm=RNE，VLEN128/256/512、SEW32、LMUL4。终止性、浮点异常标志及真实 ISA 到统一合同的形式化精化不在结论内；后者由 QEMU 差分提供有限证据。

从仓库中的包目录执行：

```sh
python3 proof/check.py --jobs 32 --run-dir /path/to/empty-run
```

包放在仓库外时，可设置 VEKTO_REPO_ROOT，或传 --repo-root。只依赖这个环境入口寻找已配置的 QCP、Coq、Zig 与 QEMU；统一库和规则工具的冻结副本均在包内。账本钉住包内文件与外部工具哈希。开发阶段使用 --development --jobs 8。--models-only 是部分运行，返回 3，不能作为验收。

运行状态只看新的 run/status.json：必须 passed=true、partial=false、whole_kernel_verified=true、rc=0。每个原版/生成版及 intrinsic 差分也保留完整命令与工具哈希。证明文件在空运行目录重新生成、重新编译；不使用历史 .vo 或 QCP 的 Admitted 模板。

复用：c14 的门禁结构、比较器、数组策略、比较器内存证明与证明生成器；c18 的加法交换律；统一库 v1.7.3。新写：二元加法桥接、双缓冲循环不变量和整核义务、原版差分、可搬移 runner。历史 f32-vadd 只用于规格与证明结构参考，不继承旧 B0 的结论。
