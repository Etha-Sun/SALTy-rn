# qu8-rsum E1 证明包

对象是 impl 中逐字冻结的 AArch64 NEON A 与最终 RVV Bopt。RVV 分别检查 VLEN128/256/512。无修复变体，未手工改写 kernel；整个获准 lowering 工具冻结于 tools-vendor，身份及统一 intrinsic v1.7.4 的 manifest 见 ledger.json。

公开规格在 spec.c 和 spec/interface.h：对任意字节输入及任意初始 uint32 输出，结果为 `(Init + sum(input[0:batch])) mod 2^32`。前提是 batch>0、非空指针、合法已初始化对象及 C-018 输入输出分离；统一以 batch+15 个可读输入字节覆盖 NEON 尾部载入所需范围。params 只要求非空，函数不解引用它。组合单元使用两个独立输出对象。

结论范围是统一 intrinsic 合同及 QCP C-shim 模型下的偏正确性；不是源 C 到机器指令的独立语义保持定理，也不是 ISA 层程序等价定理。VF 覆盖统一库允许的所有选择，尾部 lane 不要求为零。未添加计数上界或无 uint32 回绕前提。

在配置好的外部环境中，从本目录执行：

```
python3 proof/check.py --jobs 32 --run-dir <empty-directory>
```

`VEKTO_REPO` 指向外部 QCP/Coq 与 ISA 工具仓库；默认向父目录查找。可用 `VEKTO_INTRINSICS`、`VEKTO_ISA_TOOLS` 指定相同身份的库和工具。包内不依赖 work 外的冻结源码或证明脚本；外部依赖必须通过 ledger 身份检查。

门禁从冻结源码重做 lowering、注解 token 一致性检查、原版及 lowering 后 QEMU 差分、七个 C 单元的 QCP 生成、全部 Coq 义务及 VC_Correct 模块匹配、假设白名单、具体 C 调用见证、VF 非空见证、合同逐字比较和变异负控、调用闭包及 B1 官方扫描。差分包含 14 配置各 1020 用例并真实执行生成的 copy 体；有限测试不替代证明。B1 扫描器的覆盖限于其支持的 points-to/UndefStructPred 地址文本，数组安全同时依赖指针形式合同和已检查的分离逻辑义务。

只有完整运行 rc=0、partial=false、whole_kernel_verified=true 才表示通过。`--stage prepare/qcp/models/vc` 是开发入口，使用 `--jobs 8`，始终非零退出；选择性 VC 检查同样不能返回整核成功。各进程有有限外层 timeout，QCP 内存上限64GiB、coqc上限32GiB，无 Coq 战术 timeout。运行目录保留完整命令、资源快照、日志及证书。
