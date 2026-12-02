# c04 原始函数体 C/QEMU 反例门禁

依据监督者 `MSG-02a.md`，仅完成第二阶段a；不含QCP/Coq证明或源码修复。

`../difftest/harness.c` 直接include两份原始C文件，真实执行intrinsic以及XNNPACK头中的普通helper。未定义替代intrinsic、未复制修改kernel。`../difftest/cases.py`构造完整binary32输入、标准打包权重及控制集；这是测试数据生成，没有用标量参考代替A。

重放命令（目录必须不存在或为空）：

```sh
python3 cex/run.py --jobs 32 --run-dir runs/my-fresh-replay
```

预期退出码是**3**：`cex_passed=true`、`partial=true`、`passed=false`、`whole_kernel_proved=false`，因为整个证明任务仍未完成；失败为1，CLI/非空目录错误为2。第二阶段b可将本门禁的结果作为一个子门禁；不能把3当作整核证明通过。

正常运行先核对 `pins.json` 中17个工具/源码/直接依赖文件的SHA，再重编译并执行。`expected.json`包含每个反例的完整输入数据、全部输出位串、观测点位串和保护页结果；正常运行的 `results.json` 与它按UTF-8字节比较。

- 4个二进制：A/Bopt各O0/O2，`-UNDEBUG -ffp-contract=off -fno-fast-math -static`。没有fast-math、浮点误差容限或浮点重结合。
- Zig0.15.2；QEMU7.2和11.1.3；A用AArch64，Bopt用RV64GCV，VLEN128/256/512各测tail policy false/true。
- 28个执行配置（4个A，24个B）；每个跑4个固定例加124个整核差分例，再单独跑2个保护页实验。
- 数值模式分配128个float前后余量，仅用于隔离访存问题；检查原只读数组、params、输出前后canary、未写帧。输入输出用memcpy读取位模式，避免harness类型双关。
- 对比观察采用原包的“数值相等或双方NaN、±0相同”；固定反例另外要求精确的已记录位串。未展开NaN payload审计。
- 84个小整数控制例覆盖W=1,2,3,4,5,7,8,9,15,16,17,31,32,33，C=1,2,3,4,5,8，H=1,3,5,6,9，末行/尾通道、非零start和stride gaps；另40个一般有限浮点例用于暴露累加重排。

记录模式 `--record-expected` 只用于开发阶段冻结结果和依赖；第二阶段b的门禁**不得**传此参数，也不得在失败时重新生成expected。首次成功记录位于 `../runs/phase2a-record-02/`，正常空目录重放位于 `../runs/phase2a-replay-01/`。

每条构建和执行命令、输入/输出哈希、退出码、timeout和墙钟时间保存在运行目录status.json；stdout/stderr原文单独保留。每进程有prlimit内存、CPU和wall timeout，关闭core dump；jobs固定32。详细L1见 [../L1-REACHABILITY.md](../L1-REACHABILITY.md)，版本原文见 [tool-versions.json](tool-versions.json)。没有执行完整XNNPACK operator或物理硬件测试。
