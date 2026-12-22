# E1 c20：f32-vsub

冻结原版 A 与最终优化 Bopt，不修改两侧源码。Git blob、提交及 SHA256 见 ledger.json。

原版逐位不等价：`0x7fc01234 - 0x3f800000` 在 NEON 得 `0x7fc01234`，在 RVV 得 `0x7fc00000`。这是 NaN payload 差异，在历史“数值相等或双方 NaN”关系下不构成反例，不单列为新的 XNNPACK bug。

**本版已去掉“无 NaN”条件（nanfree，2026-12-21）。** 规格只含长度、指针非空、缓冲区布局（每个输入 n+3 个已定义可读 float cell，覆盖 NEON 尾部读取；输出各 n 个 cell）、`vsl_ok` 和 [VEKTO-C-018]（输入输出缓冲区两两分离）。输入可以是任意比特（NaN、Inf、Inf−Inf、±0、次正规数），padding 同样不受限制。后置条件写成 `exists L R, __return == 1 && outputs_related(n, L, R) && ... full(out_neon, n, L) * full(out_rvv, n, R)`，L、R 就是两个输出缓冲区的真实内容。RVV 一侧给出精确列表 `sub_values`（逐 lane `rv_fsub`）；NEON 一侧给出 `sub_related(n, X, Y, L)`：L 的每个 lane 与同一精确值 `nan_eqv`（比特相同或双方 NaN）。这一步由 `nl_sub_nan_eqv`（NEON 标量 FSUB 与 fp32 运算在 NaN 同余下一致，含 SNaN 静默化、默认 NaN）和 `nan_eqv_observed` 推出，观察关系 `observed`（数值相等或双方 NaN）保持原包定义，`compare_outputs` 仍真实调用并证明返回 1。

范围：统一 intrinsic C 合同下的整核部分正确性与等价性（无 NaN 条件）；LP64、小端、binary32 RNE，NEON FPCR=0，RVV frm=RNE，SEW32/LMUL8、固定 VLEN128/256/512。不包括终止性、fflags/FPSR 或 ISA/编译器到合同的形式化精化；QEMU 与 lowering 差分为有限忠实性证据。

包内冻结统一库 v1.7.4 与整个规则工具，钉住 MANIFEST-v174.json、SHA256SUMS-v174 和逐文件哈希。没有自定义 intrinsic 合同。复用 c19 的门禁、NEON 形状和比较器证明，新增减法 lane 的 nan_eqv 桥接、m8 固定主循环/动态尾部证明及差分适配；旧包证明不能继承到当前 Bopt。

```sh
python3 proof/check.py --jobs 32 --run-dir /path/to/empty-run
```

仓库外运行时传 `--repo-root /configured/repository`，或设置 VEKTO_REPO_ROOT。外部工具二进制哈希必须匹配。开发用 --development --jobs 8；--models-only 返回 3，属于部分运行。

只以新 run/status.json 为验收：passed=true、partial=false、whole_kernel_verified=true、rc=0。所有 VC 和依赖从空目录重建，逐字检查合同与变异负控、扫描 B1、检查调用规格、重跑原版/生成版和 intrinsic 模型差分。策略与整核证明均检查 Print Assumptions 白名单。历史日志和 .vo 不参与判定。
