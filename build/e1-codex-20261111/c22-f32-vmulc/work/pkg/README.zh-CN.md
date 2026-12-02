# E1 f32-vmulc

对象为冻结的原始 NEON A（SALTy-rn be16280c7）与最终优化 RVV Bopt（80feb4564），没有 kernel 修复变体。运行配置为 RVV VLEN128/256/512、e32m8；NEON 为 AArch64。结果以每次空目录运行的 status.json 为准，不能仅凭源文件或历史日志判断通过。

```bash
VEKTO_REPO=/path/to/configured/repository python3 proof/check.py --jobs 32 --run-dir /path/to/empty-run
```

包可独立搬移，外部仍需 ledger 钉住的统一库、QCP/Coq、Zig、QEMU。也可显式传 `--repo`；不依赖包外的 work/impl。开发前端检查用 `--jobs 8 --until prepare`，明确返回 3，不作为通过结果。

公开规格见 spec.c，观察关系见 spec/observation.v（与 proof/coq/Observation.v 相同）。输出逐 lane 位模式相同或两侧均为 NaN；没有数值容差，±0 在本结果中也保留。统一库中 NEON 乘法采用允许操作数交换的关系，RVV 使用 canonical NaN。NaN payload 差异由既定默认观察关系覆盖，不加 C-017/C-017b，不改代码。difftest 保留所有位差异统计。

输入字节数正且为 4 的倍数。A 输入有效 n 个 float 后还需 3 个可读、允许未定义的 padding cell；B 只读一个 float。XNNPACK 公共 include/xnnpack.h:25–31 要求 tensor 数据之后有至少 XNN_EXTRA_BYTES 个可读字节，普通架构为 16 字节；这里 A 最多需要其中的 12 字节。输出各为 n 个 float。分离逻辑要求输入、标量和两输出互斥，使用 [VEKTO-C-018]，不覆盖原地调用。params 不被解引用。只对内存范围做代码分析，测试没有保护页实验。

浮点前提：binary32，RNE，NEON FZ=0，RVV frm=RNE；编译使用 -fno-fast-math -ffp-contract=off。不比较浮点异常标志、NaN payload，也不声称编译器/真实 ISA 的端到端正确性或已证明终止性。形式结果属于共享 intrinsic 语义下 C 程序的部分正确性。

`equivalent` 调用原始两侧并返回 1，其后置条件独立保证两输出满足关系；这个返回值不是运行时比较器。Coq 闭包检查同时要求两侧完整函数体、调用器及全部策略义务通过，不能用两个未证明的函数声明替代整核证明。独立 QEMU 回归实际比较输出。

规则工具整体在 tools-vendor/ 中，门禁只运行该副本。intrinsic 合同从外部只读 v1.7.3 直接 include；门禁逐合同核对签名和全文（只忽略空白）、注入变异、检查调用闭包和 B1、从新输出重新生成 intrinsic Coq 差分文件、检查全部 Assumptions 白名单。生成的 stub 从不导入。

资源记录使用 resource.getrusage 的子进程 CPU 时间与累计最高 RSS。RSS 是子进程历史高水位，不是对单条命令独立测量的峰值；每个实际 QCP 限 64 GiB，每个 coqc 限 32 GiB，并有有限外层墙钟限制。
