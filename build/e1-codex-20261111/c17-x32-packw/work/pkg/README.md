# c17 x32-packw 证明包

原始 A/Bopt 的完整 packed-buffer 状态不等价，最小反例与实际 XNNPACK 调用依据见 [evidence/L1.md](evidence/L1.md)。批准的 Bopt_fixed 使用两处直接 vsse32 跨步存储，并将 NULL bias header 长度改成 vl2（C +3/−9）。A 源码 tokens 和 Require 保持原样；没有输出预清零前提，未写槽和间隔保持原状态。

钉住共享 intrinsic 库 v1.6.6（SHA256SUMS SHA256：27623ca91efdc62e9db33c2dad5bed71fd4fceab478b3bcbd881ed66da60dc09）和规则工具 v1.21.0。使用库发布的 where(sparse) 合同，不自定义 intrinsic 合同。包内 SparseOutputLoan、VectorWriteFacts、RunCommute、RvvGeometryFacts 和 RvvLoopFacts 是有完整 Coq 证明的调用方数学事实。

Bopt_fixed 的三个 VLEN 各265个接口字段已逐项编译通过；完整门禁从源码重新生成并组装各自的 CheckedRvv : VC_Correct。A 为228字段、18策略；比较器三个 VLEN 各12字段，包含 observer 函数体。完整实际前提的构造性堆 witness 和92项对应变异守卫一并重跑。逐项记录不替代完整门禁，当前重放结果以 run-dir/status.json 为准。

从任意 cwd 执行：

```sh
python3 /path/to/pkg/proof/check.py --jobs 32 --run-dir /empty/run-dir
```

默认完整门禁必须依次通过 pins、源码 Git blob、fuzz=0 无 offset 补丁、三侧 lowering 产物逐字重放、实际共享合同及变异、原生与生成体全状态差分、原版 C/QEMU 反例、A/B/比较器全部源码证明、B1 负控、堆 witness、实际调用闭包和最后的 pins 复核，才返回 rc=0、partial=false、passed=true。组件模式 --native-only、--neon-only、--comparator-only、--evidence-only 始终返回部分结果 rc=3；错误返回1。

原生差分20×3276例；生成体差分40×2520例；覆盖 VLEN128/256/512、两版 QEMU 与全1尾策略。执行冻结原 C 与工具生成 copy/get/set 函数体，编译使用 -ffp-contract=off。这些有限测试不代表无限域证明。硬件性能未测。

全部证明从包内 .v 重新编译，不复制历史 .vo。Coq 外层单进程600秒、16GiB，共享32槽；QCP整核生成外层1800秒、32GiB。没有战术级 timeout。Print Assumptions 只接受统一白名单，拒绝 addr_of_arrow_field_inv。B1 是文本同地址扫描，不能检查数组或不透明谓词。

结论范围是固定三种 VLEN 的 QCP C源码部分正确性，依赖钉住的 lowering/frontend 和发布 intrinsic 合同；未单独证明程序终止性或编译器到 ISA 的等价性。保留 C-018 输入/输出分离及模型的 extra_bytes%4=0 条件；真实普通 f32 FC 路径 extra_bytes=0 的证据见 L1。x32 按原始 UInt32 位模式搬运，无额外 NaN 前提。原版不等价与批准变体的等价结果分别报告。
