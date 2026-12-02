# c07 f32-argmaxpool 最终报告

主结果：冻结原版 A 与 Bopt **不等价**。计数及选择修复后的 A_fixed 与 Bopt_fixed，在下列已记录前提和共享库可信基下，满足同一个逐位输出、uint32 索引及内存 frame 合同；RVV VLEN128/256/512 均已完整重放。

从空目录执行：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir runs/phase-q-full-04
```

最终 `runs/phase-q-full-04/status.json`：`rc=0`、`passed=true`、`checks_passed=true`、`partial=false`、`proof_complete=true`，耗时 2028.719 秒，记录 1040 条完整子命令和 21 项门禁。该运行是完整成功依据；历史 partial、开发单元和差分成功不替代此结果。

## 完整证明及证据

- 实际 A_fixed C 主体：375 个主字段，包括全部 60 个安全义务；实际 Bopt_fixed C 主体：三种 VLEN 各 164 个主字段，合计 867 个主字段。每份提供者均经过完整 `VC_Correct` 模块签名检查。主函数源仅由钉住的批准规则工具生成，额外循环信息是注解；生成器检查完整 C 体 token 保留。
- 共同合同见 `pkg/spec.c`。两侧全部实际循环连接至同一 strict-GT 扫描及逐位内存模型；门禁逐字核对两个实际 C 函数与三种 RVV 单元的共同 Ensure。输入行可以在同一快照内别名；窗口外每个 Some/None cell 均保留。索引按 uint32 取模；平局保留较早候选。
- 每个实际字段、相关内存策略和非空见证均在隔离最终模块中 `Print Assumptions`，只出现 STANDARD 白名单。禁止公理 `addr_of_arrow_field_inv` 未使用。主函数及所有辅助目标的 B1 重做，重复地址左侧为零。具体假设集合、调用闭包和完整命令见最终状态及对应 stdout。
- 原版 NaN/符号零选择反例和 K=2147483649 的大计数反例均在实际 C/QEMU 重放。大计数测试使用完整初始化的 17179869192 字节合法指针表，所有条目指向同一合法行；原 A 保持初值 `4a123456/a5a5a5a5`，原 Bopt 为 `3f800000/00000000`，8 个 O0/O2/架构/VLEN 配置均复现，frame 检查通过。
- 修复版与实际工具 lowered/native 输出在全部 16 配置下重跑差分；RVV 编译实际 `.lowered.c` 和原样生成头。逐具名 intrinsic 差分覆盖 17 个 NEON、8 个 RVV 操作，O0/O2 及三种 VLEN；共 69284 个记录用例，全部原生输出重新生成 Coq 数据，并计算共享库具名函数逐位核对。所有命名项均有非零用例，测试物理缓冲区均完整初始化。

## 条件和变体

- `[VEKTO-C-018]`：全局输入、指针表、输出及索引区域分离；输入行之间允许别名。
- P、K、C 为正，原生 size_t/uintptr_t/指针取值属于 64 位表示域；所有访问窗口属于合同声明的有效数组。`native_values` 只是 C 值提升到无界 Coq Z 时的表示条件。
- `[VEKTO-C-候选]`：采用固定 XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb` 的公开额外空间约定。`include/xnnpack.h:24–32` 要求传入 tensor 数据后至少额外16字节；模型要求四 lane 读取所需的 C+3 个 cell，不要求额外区初始化。`src/operators/argmax-pooling-nhwc.c:175–199` 检查正 channels 和 stride>=channels，`:207–245` 计算池大小，`:300–370` 建立输入/输出及 indirection；`src/indirection.c:345–426` 给出输入行来源。`src/operator-run.c:987–1005` 直接调用该内核。调用路径文件哈希见 `pkg/cex/caller-evidence.json`。这些属于源码/合同分析，没有执行访问范围诊断。
- 没有 INT_MAX、排除 NaN、排除混合符号零、C%4=0、stride==channels 或 padding 初始化要求。Some/None 模型允许 stride 空隙和未初始化 padding，保留每个已知值。
- `[VEKTO-V-候选]` A_fixed：size_t 剩余计数与最后一轮饱和减9。Bopt_fixed：size_t 剩余计数及四处按严格比较掩码选择浮点值，索引逻辑沿用同一掩码。冻结原件及修复文件哈希在 ledger；门禁检查变体恰好是批准改动。此处证明的是这些修复变体，原版不等价仍是主结果。
- 编译/环境前提钉在 ledger：`-ffp-contract=off -fno-fast-math -static`，AArch64 FPCR RN/FZ=0/DN=0/AH=0，RVV XLEN64、SEW32/LMUL8、frm=RNE。观察值为输出位模式、uint32 索引和内存 frame。

## 可信基与复用

**copy 辅助的忠实性来自差分测试，不是证明**。按 MSG-02q，QCP 使用已审阅共享库的无函数体 `qcp_copy_*` 合同；原生差分执行工具生成的实际 copy 体，检查生成头 include、真实调用、无重定义及四个负向变异。NEON 的 float/uint copy 各20个静态位置、RVV 各4个位置均审核。逐 intrinsic 差分是有限测试证据，未将硬件指令语义称作 Coq 证明。

共享库为钉住的 intrinsics-v1.5，manifest SHA256 `8111d738d3819001ff6db03d4157f75f34eaafdd174c3263d1dc4e79e78a99ad`；规则工具为包内 v1.16。共享合同、类型及库策略逐字保留并有变异对照。沿用 QCP/Coq、STANDARD、共享库以及批准的 mixed_full 语义：Some 精确保留，None 载入 lane 可为任意32位模式；没有新增公理。

复用了统一 NEON/RVV 合同和具名模型、QCP 数组库、W14 的位拆解/解码及内存构造材料、W22 的门禁与完整提供者结构、库原生差分生成器和 harness。新工作包括所有位模式顺序桥、分组扫描模型、option-cell 窗口/前缀、64位游标、尾部字节写回与对齐、非空见证、整核循环注解和全部主字段提供者。粗略按内容估计，复用省去约一半基础开发量；此为工作量估计，不是计时测量。

## 重试与监督者事项

历史阶段报告保存于 `reports/`。copy 库合同问题已由 MSG-02q 解决，未另申请宏体规则。资源匹配使用已证明的普通内存策略；没有更改 C 或共享 intrinsic 合同。

主要重试：标量别名须先归一化再隐藏大型列表；零长度数组先用库空数组等价消去；局部地址运输替代全局 csimpl。尾部索引字节写回的对齐由已有 UInt 混合数组 frame 推出，没有新加前提。

`phase-q-full-01` 为整理交付文档主动终止；`phase-q-full-02` 重放通过 VLEN128 全部字段，但父 Coq 路径覆盖证明子目录导致提供者组装失败，rc=1。已统一父/子命名空间，组装检查通过后，从空目录执行本次 `phase-q-full-04`。`phase-q-full-03` 的四份整核提供者和全部 STANDARD 审计通过，但末段 QEMU 子进程异常使其正确返回 rc=1。同一已初始化输入重放三次结果一致；随后采用共享库原有最多5次进程重试并逐次留痕，结果或 Coq 不匹配不重试。失败和开发运行没有计作整核成功。

需要监督者处理的新增阻塞：无。上述 C/变体候选按共同要求留待最终统一审阅。
