# MSG-47 GEMM 证明包

本包的 MSG-47 入口是 `proof/check_gemm_msg47.py`，清单是 `proof/msg47/package-ledger.json`。旧的入口和 ledger 保留其历史范围，不表示本轮完整门禁已通过。

原版 NaN 位不等价仍为主结果。条件结果沿用冻结 spec 的 C-017b/C-018 及既有参数、布局、步长、可读范围前提；观察关系是数值/NaN 类，带符号零合并，不宣称条件位级等价。没有修改原 kernel、MSG-46 冻结注解、spec 或 intrinsic 合同。

RVV 三路输入均来自监督者 MSG-46 的唯一冻结 raw：每路2515字段，5610原生定义。旧2825/2833字段的有效性未转移。包保存新证明、完整原生接口、literal-body运输及独立审计来源。NEON为原883字段。公开链为六个9字段适配器、三个27字段全MR比较调用者及原26字段比较器，共161字段。

先预检（成功仍返回3，表示部分运行）：

```sh
python3 proof/check_gemm_msg47.py --jobs 8 --run-dir /tmp/gemm47-preflight
```

从空目录完整冷复跑：

```sh
python3 proof/check_gemm_msg47.py --jobs 32 --run-dir /tmp/gemm47-full --execute
```

只在最终 `status.json` 的 rc=0、passed=true、formal_complete=true 时认定完整门禁通过。每个coqc受32GiB地址空间及有限外层时限约束，公开单元QCP受64GiB/180秒约束，不运行整核QCP，不依赖 `/usr/bin/time`。全部模型、策略、实际类型、完整接口及STANDARD审计冷重编译，编译产物只写run目录。规则工具整体vendor在tools-vendor；统一库固定MSG-46的v1.6.6，不能在本轮冻结目标上直接迁移v1.7.3。

门禁重新检查28项合同/签名/结构体身份及负向变异，B1（含A、B三路、公开链），严格lowering及四份unit字节身份，10份公开原生目标逐字重生，原版最小NaN见证，原kernel/新辅助体、生成copy体及实际比较调用者的运行。比较调用者在主机通过检查每个ABI参数的代理读取同一序列化输入及经ISA worker核验的输出；它不冒充在主机执行NEON/RVV指令。

原版最小NaN门禁使用钉住的QEMU11，7见证×8配置，逐字对照已有记录。开发时完整历史original重跑中QEMU7/RVV128/O2返回-11、无stderr，原因未定，失败未计通过。C-017b正向测试另覆盖22配置；产品调用者覆盖18配置。旧GCC摘要不适用于新服务器，当前GCC仅在MSG-47独立清单中重新钉住，旧批准ledger未改。

搬移时只复制整个包；外部安装的Coq/QCP、Zig、QEMU及系统工具按清单校验。源码和包内工具路径从当前包位置计算；历史证据中的绝对命令行仅用于追溯，不作为复跑输入。
