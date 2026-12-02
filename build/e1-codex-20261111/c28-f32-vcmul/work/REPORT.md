# c28 f32-vcmul：条件等价验证与搬移验收完成

2026-11-30 UTC 完成。已完整读取并执行 BRIEF、E1-COMMON、E1-BATCH-NSV、MSG-LIB174 和 MSG-RESUME-NSV。当前交付版的空目录完整门禁和只复制 pkg 后的搬移完整复跑均已通过；两次均 rc=0、passed=true、partial=false、whole_kernel_verified=true。没有修改原始 A/Bopt，没有 git 提交，也没有改动本 work 外的文件。

## 结论与边界

**原版严格位相等不成立：C/QEMU 复现 NaN payload 差异。** 在既定 C-017b、C-018 和公开内存/编译契约下，A 与最终 Bopt 在 VLEN128/256/512 的统一 intrinsic 语义下已通过整核 C 层部分正确性等价验证。两侧后置条件给出完全相同的 real/imag 结果列表；没有把有限测试或旧 B0 的成功记录当作新证明。

原件逐字保存在 pkg/impl，身份与 pairing-raw.json 一致：

| 原件 | Git blob |
| --- | --- |
| A：SALTy-rn be16280c7 原始 NEON | d52d5ae144d95685d08cc9bee74c0d06354e80be |
| Bopt：optimized-rvv-kernels 80feb4564 最终 RVV | 3b7118598291501375734148ab1c83aef57b6d23 |
| 上游 harness | d1032d424450d29955047110f43c87044453fb09 |

没有 A_fixed/Bopt_fixed、语义修复、手工兼容改写或新增公理。只使用包内钉住的 rvv_ptr_lower 1.23.10 生成证明侧 C，再注入注释；注释前后 C token 身份由门禁检查。

这是显式契约下的部分正确性：不是编译器/真实 ISA 端到端正确性、完整终止性、任意硬件 VLEN 或 FP flags/traps 等价性。模型及内存/地址基础假设保留在 Print Assumptions 日志中，均通过标准白名单。原始 NaN 位差异不反驳“双方 NaN 视为相同”的观察关系；本轮也没有证明无条件的 NaN 感知等价性。

## 条件、原版差异与可达性

- **C-017b**：每个活跃复数元素的 ar/ai/br/bi、四个舍入后的乘积，以及最后实部差和虚部和都不含 NaN。依据本批第6节的用户既定裁定直接采用；不声称 XNNPACK 调用路径强制满足这个条件。padding 值不受此数值条件限制。
- **C-018**：输入、输出缓冲区两两分离，不覆盖原地调用。依据 CONDITIONS.zh-CN.md 的 C-018（建模妥协）。
- batch 正且为4的倍数，来自原始 C 的 assert；参数不被解引用，不加 params 字段值或非空要求。
- 复用旧 vcmul 公共规格的完整数组形状：每个输入是 `2*n+3` 个已有浮点值，前 `2*n` 为 planar 数据，末3个覆盖 NEON 四 lane 尾读取；输出各 `2*n`。这是明确的 FloatArray::full 内存契约，不扩称“任意未初始化 padding”的定理。XNNPACK 的 XNN_EXTRA_BYTES 及 C-021 支持所需可读范围。只做范围代码分析，没有边界访问实验。
- binary32/RNE、gradual underflow、little endian、LP64，AArch64 FPCR=0、RVV frm=RNE/vstart=0；三种固定 VLEN 下 e32m2 的 VLMAX 分别8/16/32。vf 为满足 vsl_ok 的全称参数，没有固定成 min(AVL,VLMAX)。
- 编译要求 `-O2 -ffp-contract=off -fno-fast-math`。vmlaq/vmlsq 按两次舍入，门禁检查实际编译 argv；没有为了匹配而重排计算或融合。

原版用例包含32种长度×4类输入，每个场景16248个输出 lane。每种 VLEN 均有2079处位差异，全部为双方 NaN，非 NaN 位差异为0。例如 n=3、元素1、实部：ar=80000001、ai=3f800000、br=3f800000、bi=7f800001，A=7fc00001、Bopt=7fc00000。此差异在两版 QEMU 的原始 C 函数体上复现，不修改 kernel，合并为已知 NaN 传播一类；元数据见 pkg/spec/NaN-DIFFERENCE.json，原始输出及差异表在各次完整运行的 difftest/。

L1 检查范围：本地 XNNPACK 867d5a344 的 test/vcmul-microkernel-tester.h:120/139/159 给出 planar 缓冲和直接调用约定，调用前没有 NaN 过滤；有限随机测试生成器不构成排除 NaN 的依据。src/configs/cmul-config.c:49 的默认 AArch64 注册项为 neon_u8，而非本案 u4；未证明现有默认 operator 派发到本案 A，不宣称部署中的 operator bug。更早的差分与分析记录保存在 REPORT.stage2a.md。

## 完整验收

| 运行 | jobs | rc | 秒 | 状态 |
| --- | ---: | ---: | ---: | --- |
| runs/final174-02 | 32 | 0 | 1094.640 | passed=true，partial=false，whole_kernel_verified=true |
| runs/relocated-final174 | 32 | 0 | 1011.056 | passed=true，partial=false，whole_kernel_verified=true |

完整门禁逐次重做：新生成 C/VC、全部本地模型和策略编译、B1扫描、合同逐字比较及 Require/Ensure 变异拒绝、调用闭包、body/comparator/caller 证明及 VC_Correct 完整接口、逐项 Assumptions 白名单，以及原件和工具产物的22个 QEMU 场景。比较器原函数体、工具 copy 原函数体和独立标量 oracle 均实际执行；错误输出负控在 C 比较器中被拒绝。所有运行均从源编译本案依赖，不复制旧 .vo。

义务按实际配置计数：NEON98、RVV87×3、公共单元30×3，共449项；不是449个独立 kernel。body/strategy Assumptions 共548区块，另有14项数学/见证审计。公开结论依赖这些完整闭包，不以辅助引理数量替代整核目标。

统一库是只读 intrinsics-v1.7.4，ledger 钉 MANIFEST-v174.json、SHA256SUMS-v174 并校验全部发布清单；旧缺项已解决。包内工具整体 vendor 并钉值。QCP/Coq、StrategyCheck、qcp/qcp-env、Zig/QEMU、原生 intrinsic 头及系统工具均钉住。包内无写死的本工作目录绝对路径。

首轮 final174-01 已完整通过（1054.848秒），但复现清单复核发现 StrategyCheck 等未单列钉值；随后补齐并重新验收。原包封存于 archives/final174-01-inputs/pkg；与交付版只有 proof/seal.py 和 ledger.json 不同，C、规格、证明及验证器逻辑未变。这条旧清单运行不冒充最终交付版的验收记录。

运行命令（work 下，run-dir 必须为空）：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir runs/final174-02
python3 relocation-check/pkg/proof/check.py --repo ../../../.. --jobs 32 --run-dir runs/relocated-final174
```

复制审计见 relocation-check/copy-audit.json：只复制 pkg，111个文件逐字节相同，包括 ledger；不复制 work/impl 或运行目录。复跑结束后再次逐文件核对，原包、搬移包与复制审计仍完全相同。汇总收据见 VERIFICATION-SUMMARY.json。

## 复用、成本与重试

复用统一库全部 intrinsic 合同/模型；旧 vcmul 的 planar/padding 分析和数组地址有效性方法；c19 的 FloatLib 交换律、观察关系、比较器及数组策略；c22 的已证字段地址引理和新鲜重放/闭包结构。旧 intrinsic 合同、B0证明和历史成功记录不继承。

新写组件模型、C-017b 计算图条件、两次舍入桥接、NEON实虚部/尾部引理、RVV流水块和循环证明，以及本案包门禁和差分 harness。粗估复用省去约一半准备设计工作；没有无复用对照，不宣称实测时间收益。详情见 pkg/proof/REUSE.md。

final174-02 的子进程累计 user CPU约8084.93秒、system约264.18秒，RUSAGE_CHILDREN maxrss为1879296KiB（约1.79GiB，非并发总峰值）。QCP限64GiB、coqc限32GiB，均有有限外层timeout，无战术级timeout，资源记录用Python resource，不依赖 /usr/bin/time。开发配置 --jobs8，最终 --jobs32；实际并发随依赖和独立义务数量变化。

开发失败、诊断、外层限额和修改理由详见 RETRIES.md 与各 stamped 日志。包括注释偏移、依赖顺序、证明脚本形状和 Witness 归约问题；没有因这些失败缩小数值条件或改写 kernel。精确会话token/金额、整体模型处理时间不可观测，由监督者汇总；不记作0。性能未测。

## 需要监督者

当前无新的库/工具缺项、无修复提案或需签字的人工兼容改写；要求的完整门禁及搬移复跑均已完成。论文表中须保留原版NaN位差异与C-017b条件结论、完整数组契约、三种固定VLEN和部分正确性边界。

搬移运行耗时 1011.056 秒，累计 user CPU 8079.22 秒、system 253.05 秒，子进程 maxrss 1881512 KiB。交付版两次完整门禁墙钟合计 2105.696 秒；不含开发失败、初版复检和人工等待，相关记录另存。
