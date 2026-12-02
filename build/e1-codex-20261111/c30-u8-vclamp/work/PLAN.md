> MSG-02 更新：改用 intrinsics-v1.7.4；监督者批准 Bopt 两个字段改为 uint32_t，共两行。旧缺项已解除，继续证明及完整门禁，不再停在 PLAN 或审批处。

# c30 u8-vclamp 重做计划（2026-11-29）

## 对象与差异

A 为冻结的 `impl/u8-vclamp.A-neon.c`（be16280c7），Bopt 为 `impl/u8-vclamp.Bopt-rvv.c`（80feb4564）；不读取本地 kernels/target。分支实际为 vekto；仓库已有大量其他任务修改，全部保留。

A 使用 XNNPACK 的 uint32_t min/max，bulk64 做 max→min，8 字节循环及尾部做 min→max；用 C-019（lo≤hi）统一顺序，C-018 排除输入输出重叠。尾部输入可读范围按代码分析保留 7 字节 padding。Bopt 是 e8m8 的预加载、计算、存出流水循环，需覆盖 VLEN128/256/512，不能用旧 B0 证明替代。

最优先反例：Bopt 自带 params 定义为 uint8_t min/max，与 XNNPACK uint32_t min/max（offset 0/4）不一致。在小端、合法上下界 20/200 的初始化表示中，Bopt 从 offset 1 读到 max=0，预期所有输出变成 0。必须区分“相同逻辑参数经重新打包”与“相同 XNNPACK 参数表示”的接口语义，前者不能消除后者的 bug。

## 复用

- 必须使用 intrinsics-v1.7.3，钉住 MANIFEST-v173.json 和库文件 SHA256，不复用旧 intrinsic 合同。
- 旧 verified/u8-vclamp/spec.c、FullU8/U8Logic.v、U8KernelLogic.v 和 RvvRepair/Policy.v 可复用数学定义、clamp 交换与 VL 推理；旧 RVV packed struct 桥不可直接继承。
- W12 pkg-v3/spec/unit_goal.v、observation.v 与 NEON 证明方法可复用；该包是 NEON↔AVX2，并非 Bopt 证明。
- c14 pkg/proof/check.py、ledger.json 作为结构参考；最终 runner 改用 Python resource，无 /usr/bin/time 硬依赖，工具整体 vendor，可搬移复检。
- 预计这些现成资产省去共同 clamp 数学和门禁结构的重新开发；没有受控成本对照，不声称测得节省比例。

## 库检查

NEON 所需 load/store、u8 min/max、dup/get_low、ext/reinterpret、lane store 在统一库有相应合同。RVV e8m8 的 vsetvl/load/store 有合同；当前检索未发现 `__riscv_vmaxu_vx_u8m8`、`__riscv_vminu_vx_u8m8` 对应合同，需穷尽整个库核实后按规则出 REQUEST-INTRINSIC.md，不得包内补写。

## 执行与预计工作量

先在 QEMU 上执行冻结 A/Bopt，输入输出分离，显式足够可读 padding，记录工具哈希、完整命令、退出码。核对 XNNPACK 定义、init、config 和 scalar 原函数依据。若真实布局 bug 复现，先交 FIX-PROPOSAL.md，未批准前不生成修复版证明。若库缺项则同时交 REQUEST-INTRINSIC.md。

反例与 L1 分析预计半小时级；获批并补库后的证明需重建流水循环不变量，预计数小时，不因工作量单独停。开发 jobs=8，最终门禁 jobs=32；QCP 64 GiB、coqc 32 GiB 外层有限 timeout。当前阶段只做小型编译与 QEMU，未启动批量证明。仅按本批列明的停止条件停下。

## 2026-12-01 / MSG-c30-03 继续

监督者已发布 v1.7.6：新增独立 qcpo_vld1_u8_mixed，旧 full 合同不变，并提供官方 QCP-only 别名与可靠转换策略。pkg 已切换并钉住 MANIFEST。恢复 batch 字节 full + 7 字节 undef 的原定输入域，不要求初始化额外字节。

新证明路径使用 mixed 关系的已知前缀性质、短尾部按位分支及标量 clamp 前缀拼接。NEON 的两处 full+undef→mixed 入口使用统一库内存引理；显式 eval_addr 改写替代耗时的通用地址化简。比较器、具体 C witness、三 VLEN spec 调用、合同匹配/变异、调用闭包、B1 扫描、假设审计与可搬移完整门禁已实现。开发组件分别验证后，从空目录执行 --jobs 32 完整复检；完成后只复制 pkg/ 再完整运行。BOPT-001 两行批准修复维持不变。
