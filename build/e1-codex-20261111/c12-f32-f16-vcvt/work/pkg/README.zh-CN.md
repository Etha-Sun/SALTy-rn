# E1 c12 f32 → f16：冻结原版与 C-017

主结果：冻结原版不等价。输入 `0x7fc00000` 时，A 输出 `0x7e00`，Bopt 输出 `0x7c00`，保留为 Bopt 的 NaN 处理缺陷。XNNPACK 调用路径没有排除 NaN；C-017 是用户明确批准的条件结果，不声称它由调用路径保证。

条件目标：[VEKTO-C-017] 所有逻辑输入非 NaN，允许正负无穷、次正规数、正负零及所有有限值。在这个域下证明原版 A 与原版 Bopt 的 uint16 输出逐位相等。两份 kernel 均不修改，保留 Bopt 的 FMA、流水调度及 VL 选择；V-002 修复补丁只留在包外历史目录。

完整重放（运行目录必须为空）：

```sh
python3 proof/check.py --jobs 32 --run-dir /tmp/c12-full-replay
```

只有完整重放可以返回 0。`--evidence-only` 返回 3；各形式证明子阶段返回 3，不能单独宣称整对已验证。顶层 `status.json` 的 `rc=0, partial=false, whole_pair_verified=true` 表示上述条件目标完整通过。

证明是 QCP C 级部分正确性。统一 intrinsic 模型、RNE、地址范围、[VEKTO-C-018] 输入输出分离均为显式前提。NEON 另需三个任意可读 padding float；C-017 约束逻辑输入，不约束不参与输出的 padding。RVV 覆盖 VLEN128/256/512、SEW=32、LMUL=8，量化满足库 `vsl_ok` 的 VL 选择函数。没有新增公理；每个实际义务及严格 `VC_Correct` 均接受 STANDARD 白名单审计。

`spec/KernelModel.v` 的 `c12_no_nan` 是非 NaN 条件。双侧 kernel 分别证明各自的功能模型；`spec.c` 的比较器要求 `c12_no_nan(F)`，`spec/BlockEquality.v` 以这个前提连接两侧模型。`SpecWitness.v` 给出条件域见证及合法 VL 选择，空间资源仍为显式分离逻辑假设。零输入实例在 C/QEMU 中执行。

门禁从空目录重建统一库、模型、全部实际 kernel/spec/comparator 义务，重跑原版与规则工具 lowering 产物的 C/QEMU 差分、NaN 反例、源/工具哈希、合同逐 token 比较及变异拒绝、B1 扫描和调用闭包。`compare.c` 和工具生成的 copy 原函数体均直接执行。B1 仅检查文本 points-to/struct-undef 地址，不检查数组谓词。有限测试不替代证明。

包可搬移。包内路径相对包自身解析；外部统一库 v1.6.2、规则工具 v1.19 与证明环境由 ledger 钉住。门禁通过工具原有的 `RVV_PTR_LOWER_REPO` 接口指定外部工具链根。编译前提为 `-O2 -static -ffp-contract=off`；每个 coqc 有外部墙钟和内存上限，批运行配置 32 workers。
