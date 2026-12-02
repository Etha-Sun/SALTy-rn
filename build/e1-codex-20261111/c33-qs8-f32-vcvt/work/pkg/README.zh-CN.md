# E1 qs8-f32-vcvt：冻结 NEON 与最终优化 RVV

目标 A：SALTy-rn@be16280c7812a7459c26c3ce82a47339a3d07718；Bopt：optimized-rvv-kernels@80feb4564cb470de301062109b6f89db672bdf9d。`impl/` 保存原版，未作语义修复。原域反例 zero_point=128、input[0]=0、scale=1、batch=1：A=-128，Bopt=128，由门禁在 QEMU 的 VLEN128/256/512 现场复现。

共同规格使用 C-007（-128≤zero_point≤127）、C-018 的不重叠调用，以及分离逻辑中明确的数组/参数字段所有权。batch 为正且输出对象容量可用，输入包括尾部共 batch+7 个可读字节；padding 的字节值任意。`sizeof(int8_t)=1` 与列表长度事实是 ABI/数组谓词的显式展开。scale 可取任意 binary32。输出观察为数值相等或双方 NaN，忽略 NaN payload，合并正负零；不观察浮点异常标志。

证明范围为 C 层 QCP 部分正确性，相对于固定统一 intrinsic 合同、QCP 标准内存/地址公理和规定的浮点环境。固定 VLEN 为 128/256/512，AArch64 FPCR=0，RV64 V1.0、vstart=0、frm=RNE。不是机器码/编译器/完整 ISA 的端到端证明。库定义的可信性证据包括审阅和现场 intrinsic 差分测试。

从空目录完整复跑：

```sh
python3 proof/check.py --jobs 32 --run-dir /path/to/empty-run
```

只有完整门禁可 rc=0；`--stage prepare` / `--stage proofs` 是开发模式，总是非零。失败与部分运行的 `status.json` 不会标记整核通过。外层命令记录完整参数、退出码、墙钟、有限内存和 timeout；资源总量使用 Python resource，不依赖 `/usr/bin/time`。逐义务没有 Coq timeout 战术。

依赖库完整冻结在 `deps/intrinsics-v1.7.4/`，工具完整冻结在 `tools-vendor/`。ledger 钉住新库 MANIFEST-v174.json、SHA256SUMS-v174、原版源码、规则工具、证明源文件和外部工具链哈希。门禁只调用包内规则工具，不读取仓库工作树的 kernel。外部 QCP/Coq 与 Zig/QEMU 位于安装环境；包在仓库之外时，设置 `VEKTO_QCP_HOME` 与 `VEKTO_ISA_TOOLS`，例如分别指向 `.local/qcp` 和含 ziglang/QEMU 的工具目录。更换路径不更换允许的二进制哈希。

每次完整运行重新 lowering、生成 QCP 目标、逐义务证明、装配 VC_Correct、在仅 Require 的环境审计完全限定名假设、扫描 B1、逐字合同比较和变异检查、现场复现原版反例、原版/lowering 差分、intrinsic/Coq 模型差分、实际 copy 体和比较器体测试及非空见证。历史 evidence 不参与通过判定。Coq 非空数据见证与原生 C 中分离对象的合法调用一起检查。

开发脚本和历史运行放在包外的 work 目录；最终门禁仅需要本包以及已钉住的外部工具链。结果以新运行的 status.json 为准。

所有验证器以独立 run 目录为工作目录，求解器缓存不进入源码身份；全部门禁结束后再次核对包内源码哈希，保证运行不会改变钉住的证明包。
