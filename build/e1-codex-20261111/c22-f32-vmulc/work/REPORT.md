# c22-f32-vmulc 报告（2026-11-29）

## 状态
**已完成：原始 A 与最终 Bopt 在公开规格下、VLEN128/256/512 的 C 层部分正确性等价验证。** 没有 kernel 修改，没有新增无 NaN 条件。首轮完整门禁和只复制 pkg 后的搬移完整复跑均 rc=0、passed=true、partial=false、whole_kernel_verified=true，两次均配置 --jobs 32。

## 目标与结论边界
A = keaganchern/SALTy-rn@be16280c7 的 kernels/source/f32-vmulc.c，blob `39fd3390d8e042bf8f5fde315fec22a11bc3c10f`。Bopt = keaganchern/optimized-rvv-kernels@80feb4564 的 f32-vmulc.c，blob `b5035ebe8ffcc291bb2a283aedcb09c5256befa1`。原始 harness blob `08b01656760846bb73e2ea7a7e410ee987b7520d`。三份冻结文件逐字保存于 pkg/impl；没有读取工作树 kernels/target 的实现，没有修改 A/Bopt。

目标观察关系为输出逐 lane 比特相等或两侧均为 NaN，无数值容差，保留 ±0。它比默认“数值相等或同为 NaN”更强。RVV 固定 VLEN128/256/512、e32m8；不是任意硬件 VLEN 结论。浮点为 binary32/RNE，NEON FZ=0，RVV frm=RNE。形式证明是统一 intrinsic 语义下 C 程序的部分正确性，不扩称编译器/真实 ISA 端到端正确性或终止性证明；不比较浮点异常标志。

## 条件和变体
- [VEKTO-C-018] 输入 A、标量 B 和两输出缓冲区两两分离，不覆盖原地调用。依据 research/project-plan-20261102/CONDITIONS.zh-CN.md 的 C-018（当前第 65 行），按用户既定建模妥协直接采用。
- batch 正、为 sizeof(float)=4 的倍数；来自两份冻结 C 的 assert。
- A 的 input_a 有 n 个已定义 float，之后还有 3 个可读、可以未定义的 padding cell；input_b 只需一个 float，输出各 n 个 float。A 尾部 vld1q_f32 的范围直接静态推出；benchmark/XNNPACK/include/xnnpack.h:25–31 要求调用者提供 XNN_EXTRA_BYTES（普通架构 16 字节），覆盖所需最多 12 字节。只做可读范围分析，无保护页实验。
- params 没有被解引用，不给它加入多余的字段值前提。
- 编译固定 -O2 -fno-fast-math -ffp-contract=off，并由门禁核对实际编译 argv。
- 无 C-017/C-017b，没有新增“无 NaN”条件，没有新增公理、没有修复变体或兼容补丁，无需 FIX-PROPOSAL。

## NaN 位差异（保留的原版证据）
每种 VLEN 的原版回归均比较 3,000 组、366,480 个输出元素，观察关系差异为零，各有 22,922 个 NaN 位差异。例如 n=7、b=0x00000000、a[6]=0x7fc12345 时，QEMU 中 A[6]=0x7fc12345，Bopt[6]=0x7fc00000。它说明原版不逐比特等同；这是既定 NaN 观察关系明确覆盖的差异，不是该规格下的不等价反例，也不当作真实 kernel bug 修复。

具体 NaN 原版输出、对应输入和原始输出文件哈希另见 NaN-DIFFERENCE.json。

原版/工具生成版本在 QEMU 7.2 与 11.1.3、三种 VLEN，以及 7.2 的 tail-all-ones 配置共 22 个场景上重跑，源输入包含 NaN/Inf/±0、次正规、极值、随机位和块边界长度。新 intrinsic 差分覆盖 8 个 NEON + 5 个 RVV 名字，重新生成 23 个 Coq 数据检查文件，NEON 9,220 个样本、RVV 6,167 个样本，两个变异负控均拒绝。测试是模型忠实性的有限证据，不代替整核证明。

## 实现与复用
- 唯一 intrinsic 合同来源是只读 intrinsics-v1.7.3。ledger 钉住 MANIFEST-v173.json、SHA256SUMS 和库的 454 个文件；453 条发布校验全部吻合。不复制或改写本地 intrinsic 合同。
- 完整 vendor 当前 rvv_ptr_lower 1.23.10，所有源码和配置被 package_sha256 钉住，门禁只调用包内副本。两侧 lowering 无拒绝。注释注入后核对 C token 不变；原始 source 身份另核 blob/sha256。
- 旧 vmulc 包用于理解 scalar 广播规格和复用 local_field_address；不复用其旧 intrinsic 合同、fp32_mul NaN 数值假设或旧通过结论。
- c14 模板复用 Memory.v、数组策略、QCP/闭包/Assumptions 门禁与差分生成器结构。针对本目标新写 NaN 观察桥、广播乘法 lane 证明、循环/尾部证明和公共调用器。
- 两条 scalar 策略在包内定义并经 StrategyCheck/Coq 证明可靠。same_bits 是 Coq 等式；不能把 NaN 标量的内存身份替换为不自反的浮点 ==。这不增加可信公理。
- 复用节省粗估：门禁与差分脚手架约一半直接沿用或改自 c14，避免重建 13 种 intrinsic 的语义与通用测试。没有无复用对照，未量化时间节省比例。自己的数学模块约 350 行，目标手证约 329 行，所有目标证据重新生成。

## 验证与复跑
开发 `python3 pkg/proof/check.py --repo ../../../.. --jobs 8 --until prepare --run-dir runs/prepare03` 返回 3：这是预期的部分运行，不冒充完成。所有 profile 的符号执行、goal 类型检查、B1、合同全文比较和变异检查通过。

完整门禁命令：
```
python3 pkg/proof/check.py --repo ../../../.. --jobs 32 --run-dir runs/final01
```
首轮命令 rc=0；详见 runs/final01/status.json、logs/final01.log。201 项义务全部通过：NEON 57、RVV 42×3、公共 equivalent 6×3。闭包审核了 294 个 kernel/调用器/策略 Assumptions 区块，全部仅使用白名单；没有 addr_of_arrow_field_inv。B1 扫描在全部 profile 上均为零重复地址。

原始包与 relocation-check/pkg 的 106 个文件逐字节相等（包括 ledger.json），见 relocation-check/copy-audit.json。搬移完整复跑命令：
```
python3 relocation-check/pkg/proof/check.py --repo ../../../.. --jobs 32 --run-dir runs/relocated-final01
```
搬移复跑 rc=0，详见 runs/relocated-final01/status.json、logs/relocated-final01.log。

| 完整运行 | jobs | rc | 秒 | kernel/调用器义务 | 闭包 Assumptions 区块 |
| --- | --- | --- | --- | --- | --- |
| runs/final01 | 32 | 0 | 523.529 | 201/201 | 294 |
| runs/relocated-final01 | 32 | 0 | 527.519 | 201/201 | 294 |

两次都重新执行全部符号执行、Coq 编译、B1、合同全文比较/变异、调用闭包、见证、原版与工具产物的 22 场景差分，以及 23 个新生成 intrinsic 模型检查和两个拒绝的负控。包的 106 个文件在搬移前后仍逐字节相同。汇总见 VERIFICATION-SUMMARY.json。

每个 QCP 限 64 GiB，每个 coqc 限 32 GiB，均有进程外层有限 timeout，无战术级 timeout。资源来自 Python resource.getrusage；children_maxrss 是累计子进程高水位，非独立每条命令峰值。未使用 /usr/bin/time。

## 需要监督者
当前无新的 intrinsic/工具缺项、无待裁定条件、无修复提案或人工兼容改写。完整门禁和搬移复跑均完成；可按 pkg/README.zh-CN.md 的入口独立复检。

性能未测；没有 kernel 代码改动，不作性能收益声明。首轮门禁子进程累计 CPU 约 2,132 秒；记录的子进程最高 RSS 为 1,631,804 KiB（约 1.56 GiB，不代表并发 aggregate 峰值）。开发、失败与重试成本另保留在事件流和 RETRIES.md。总体时间/token 成本由监督者汇总；token 与金额在本 worker 中不可见，不伪造估计。

两次完整门禁墙钟合计 1051.048 秒（开发和失败另计）。重试明细见 RETRIES.md，日志与中间状态均保留在 logs/ 和 runs/。
