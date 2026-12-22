# E1 f32-vsqrt 证明包

冻结原版 A（NEON）与最终 Bopt（RVV）；生产 C 源码保持原样。原版存在 NaN payload 位差异；在 C-018（缓冲区互不重叠）与明确可读范围、浮点环境下，**不带任何 NaN/有限值/非负条件**（输入可含 NaN、Inf、负数、-0），验证三种 VLEN 的 C 层部分正确性及两个输出按 R-000（数值相等或同为 NaN）相关。最终验收结果见包外 REPORT.md 与运行目录 status.json。

从空目录完整运行：

```sh
python3 proof/check.py --jobs 32 --run-dir <empty-directory>
```

包可在已配置工具链的仓库内移动；移出仓库时用 `--repo-root <configured-repository>` 指定外部 QCP、Coq、Zig、QEMU。统一库 v1.7.4 和规则工具完整副本在包内；版本、SHA256、编译参数、资源上限、输入条件在 ledger.json。check.py 不使用历史 checker 结果或旧 .vo，生成物只写入 run 目录。

开发完整流程用 `--development --jobs 8`，模型阶段可加 `--models-only`；开发/部分运行返回 3，不作为最终验收。QCP 64 GiB、Coq 32 GiB，各进程有限 timeout；无 Coq 战术级 timeout。

规格入口为 spec.c，按三种 VLEN 替换 E1_RVV_MAXVL 后添加两侧已证明的逐字合同。equivalent 的 Ensure 直接保证两个输出数组均持有相同 sqrt_values 列表；返回值 1 依赖两次被证函数调用的后置条件，没有另定义未经验证的比较器。

有限差分不是全输入证明。结论以统一 intrinsic 合同及确定性规则工具的语义保持为 source-to-model 信任边界，不含 ISA 精化、编译器正确性、终止性、fflags 或性能结论。
