# c13 qu8-vadd-minmax

原版 A 与 Bopt 不等价；本包保留原始 C/QEMU 反例，并验证原版 A 与修复变体 Bopt_fixed（[VEKTO-V-候选] V-003）的逐字节输出关系。V-003 供监督者预审，不把变体结果归给原版 Bopt。

从空目录执行完整门禁（已配置的本服务器环境）：

```sh
python3 proof/check.py --jobs 32 --run-dir /绝对路径/新的空目录
```

只有六个整核接口、三个 comparator/equivalent 接口及全部依赖检查通过才返回 0，并写入 `passed=true, partial=false, kernel_proved=true, pending=[]`。没有 skip/update/selected-goal 模式。失败保留日志和 `partial=true`。开发用子脚本的 rc=3 不代表整核通过。

固定输入和工具见 `ledger.json`。原件在 `impl/`；语义补丁、冻结修复源和逐处说明在 `variants/`。门禁以 fuzz=0 重建变体，使用包内钉住的 rvv_ptr_lower 1.18.0 重新 lowering，并逐字比较冻结产物。共享工作树的后续工具更新不改变本包版本。统一 intrinsic 库固定为 v1.6，清单 SHA256 为 `c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f`。

公开条件是正的 batch、有效参数矩形范围（Ma/Mb 均为 ±2²¹，含 subtract 与反向参数顺序；shift 为 12..30）、输入 n+7 个 byte 可读、输出 n 个 byte 可写，以及 C-018 的缓冲区两两不重叠。参数对象按合同持有。参数依据和 padding 依据见 `proof/L1-REACHABILITY.zh-CN.md`；矩形范围覆盖有效 init，不增加参数相关性限制。两侧的公开合同严格逐字比较并做变异检查。`c13_bytes` 只出现在 NEON 循环不变式中，在入口从已有 UCharArray 合同证明；它不是新增的 Require。

`spec.c` 是 VLEN128 的规范单元；256/512 由同一生成器渲染相应容量的 `vsl_ok` ghost 参数。三个 profile 的普通 C token 完全一致。门禁分别 fresh 生成和检查 VLEN128/256/512，不主张任意硬件 VLEN。

每次完整门禁重做：原版反例、修复回归、实际 copy/原 init/原 scalar 函数体执行；两侧 intrinsic 的 native/Coq 差分及观测位负对照；六份整核 QCP/Coq 证明（每侧每 profile 全选）；六组策略可靠性和假设检查；三个规范/比较器证明；合同变异、调用闭包、普通 C token、B1 标量/struct/数组扫描；实际比较器 C 函数体和非空见证检查。

预期接口规模为 798 项实际 C VC（NEON 152×3，RVV 100×3，规范 14×3），另有 29×6 项策略可靠性字段。源码、工具和模型的哈希在运行前后都校验。并行固定 32；每个 coqc 有有限外层时限和 16 GiB 内存上限，32 个 worker 预算 512 GiB；不使用 Coq 战术级 timeout。

结论属于采用已审 intrinsic 合同的 C/QCP 模型。QCP 检查部分正确性；源循环分别减 8 和减正的 VL，数值下降事实另见 `spec/Termination.v`。没有声明编译器到汇编的形式化 refinement。intrinsic 原生差分是合同忠实性的有限执行证据。`SpecWitness.v` 证明公开纯前提和期望输出；真实 C harness 提供独立缓冲区与原 init 调用，不把纯见证表述成抽象 heap 构造定理。

编译固定 `-ffp-contract=off` 等 ledger 前提。只比较输出 byte 和合同保留的内存；不比较 ISA 状态标志。负 shift 不在本案有效 init 范围，不声明修复变体对任意手工参数都安全。没有性能结论。B1 扫描是文本地址检查，不是完整别名判定器。

环境依赖是 ledger 中钉住的服务器工具链和 XNNPACK 参考文件；新 clone 本身不是配置好的证明环境。包内路径独立于包所在层级，外部工具根固定为当前已配置的 `/srv/home/yuechunsun/tools/lean`。
