# E1 qu8-f32-vcvt

冻结原版 A（NEON）与最终 Bopt（RVV）位于 impl/，不作源码修复。裸接口的 int32 zero_point 域存在不等价反例：n=1、input[0]=0、zero_point=256、scale=1，A=-256、Bopt=0。门禁现场复现该主结果。

条件目标使用已批准 C-007（uint8 零点）和 C-018（输入输出分离），n+7 可读输入字节，n 个 float 输出容量，参数字段所有权以及 spec.c 的长度/容量前提。scale 允许全部 binary32；观察为逐元素数值相等或双方 NaN，合并正负零。这不是比特等价，程序组合需消费者尊重该观察。

统一库为 contracts/intrinsics-v1.7.5，清单与源哈希由 ledger.json 钉住；规则工具完整 vendor 在 tools-vendor。生成器仅向 tool lowering 的函数体加证明注释，并检查去除注释后 token 一致。proof/coq 为本题数学/内存证明，不定义本地 intrinsic 合同。

完整门禁从空目录重建所有模型、策略、两侧 C 义务和规格，编译所有 VC 并装配 VC_Correct；检查假设白名单、B1、合同逐字比较和变异拒绝、调用闭包、见证、原版反例/条件差分、lowering 和实际 copy 体差分、相关 intrinsic 对新生成 Coq 数据的差分。仅完整运行允许 rc=0；--stage 调试运行固定非零。

```
python3 proof/check.py --jobs 32 --run-dir <empty-directory>
```

工具环境可通过 VEKTO_QCP_HOME（含 env-exec.sh 和 runtime/）及 VEKTO_ISA_TOOLS（含 ziglang 和 QEMU）配置；在仓库内默认查找根目录。复制到仓库之外需显式设置这两个环境变量。开发使用 --jobs 8 和 --stage；QCP≤64GiB、coqc≤32GiB，有限外层 timeout，资源使用 Python resource 记录。

门禁保留 QEMU7.2；若出现监督者已裁定的空 stderr 偶发 -11，保留本次失败记录，在新目录重跑一次，不自动忽略该退出码。包内历史 evidence 仅用于审计，不作为门禁成功依据。整核成功状态以实际运行目录的 status.json 为准；论文保证边界是 C 层部分正确性，不含终止性或完整 ISA/编译器正确性。
