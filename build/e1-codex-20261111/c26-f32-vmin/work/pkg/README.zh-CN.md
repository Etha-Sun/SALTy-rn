# E1 f32-vmin（新服务器重建）

主结果是冻结原版 A≢Bopt：单侧 NaN 时，NEON FMIN 传播 NaN，RVV minimumNumber 返回数值操作数。保留源码不改。另验证 C-017（输入无 NaN，历史 C-002）及 C-018（缓冲区两两不重叠）下的条件等价，目标 VLEN 128/256/512、SEW32、LMUL4。

完整状态以新运行目录的 status.json 为准。部分运行始终非零退出；开发产物或单独已编译的引理不是整核证书。

在配置好 QCP 2.1.4、Coq 8.20.1、统一库 v1.7.3 和仓库 Zig/QEMU 的环境执行：

```
VEKTO_REPO=/path/to/configured/repository python3 proof/check.py --jobs 32 --run-dir /path/to/empty/run
```

包可以复制到别处，VEKTO_REPO 指向只读外部依赖；规则工具必须使用 tools-vendor 内钉住的副本。未指定 VEKTO_REPO 时从包与当前目录的祖先自动查找配置好的仓库。运行资源由 Python resource 记录，不依赖 /usr/bin/time。每个 coqc 32 GiB/900秒，QCP 64 GiB/900秒；runner 总阶段限额另见 status 命令。

spec.c 是公开条件/观察/调用链；impl/ 是冻结原版；proof/coq 是数学模型与证明；proof/manual 是已选定战术；difftest 实际重编译原版和 lowering 产物并执行生成的 copy 体与 C 比较器，保留位模式。

观察是数值相等或双方 NaN，±0 等价。条件版实际上证明两侧输出的 fp32 列表完全相同，再导出该观察；没有默默修改 min 的 NaN 语义。QCP 只证明显式 intrinsic 合同和内存模型下的模块化部分正确性；不证明编译器、ISA 模型精化、FP flags/traps 或完整终止性。NEON 输入各带三个额外可读 cell，输出仅 n cell。vf 是全称参数，允许库的 RVV 三段 vsetvl 关系，未固定为 min。

NaN 反例的 L1 分析见 difftest/REACHABILITY.zh-CN.md；原地/重叠缓冲区不在本条件结论中。性能未测。旧服务器的状态没有继承为本轮证据。
