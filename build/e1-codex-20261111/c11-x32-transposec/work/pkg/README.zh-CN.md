# x32-transposec：完整证明重放包

A 为冻结的 SALTy-rn NEON `be16280c7`；Bopt 为冻结的 optimized-rvv-kernels `80feb4564`。统一库钉定 intrinsics-v1.6.6，规则工具钉定 rvv_ptr_lower 1.21.0。唯一人工兼容改写为已获用户签字的 `bh = bh;`，没有语义修复变体。

从本目录运行（输出目录须为空，且位于 pkg 外）：

```sh
python3 proof/check.py --jobs 32 --run-dir /tmp/c11-complete-replay
```

入口重新校验完整源码清单和发布库 manifest，并使用同一校验器拒绝合同变异；重放 lowering 和签字补丁；执行原版及 lowering 的 O0/O2 原生差分（RVV 三种 VLEN）；重新生成并证明 NEON 387 个字段、RVV 每种 VLEN 441 个字段及策略字段；验证公共 caller 的真实 C 函数体；组装联合 Coq 证书，并对其全部依赖运行递归 coqchk。只有全部完成才返回 0。`--preflight-only` 始终返回 3，不能作为完整门禁。

证明使用 C-018（输入/输出分离）、既定正宽高调用域以及 C-031/C-024（完整输入窗口属于一个对象、跨度和尾后地址可表示且不回绕）。H=1 时没有全局有符号 stride 上界。原版冻结源码在 impl/；调用域依据和 option-valued 输出 frame 见 spec/DOMAIN.zh-CN.md。

结论限定所列 LP64、小端、QCP/C 内存模型和发布 intrinsic 合同。内核合同保留未写输出位置的原有 option 值；两侧共同后置条件逐字核对为同一 `xt_result`。`spec.c` 是顺序调用两侧的公共验证规格，第二次调用通过已证明的结果幂等性连接同一观察。它不是内核修复，也没有替换内核代码。包不声称 ISA 级证明或另行建立 C 总终止定理。

每个内核字段均从源码重新 coqc。不同 VLEN 共享本轮已经编译并检查的模型对象，避免 Coq 的依赖版本冲突；不复用旧内核证明二进制。最终联合 coqchk 递归检查共享模型、所有内核字段、策略与公共 caller。所有进程命令、外层限时、退出码、假设和哈希写入指定 run 目录。

只需复制 pkg/ 即可重放。安装的编译器/验证器按 ledger 中哈希定位；其它安装位置可设置 `VEKTO_TOOLCHAIN_ROOT`。不需要 work/impl、work/runs 或工作区内其它文件。
