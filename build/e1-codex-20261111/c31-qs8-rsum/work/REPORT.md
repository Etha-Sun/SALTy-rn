# c31 qs8-rsum E1 验证报告

**已完成交付验证：主目录及仅复制pkg后的搬移完整门禁均成功（jobs32、rc=0、partial=false）。**

## 结论与范围

冻结的 NEON A 与最终优化 RVV Bopt 在 C-004/C-018 下满足同一数学输出合同：`Init + sum(input[0:n])`，保持输入与外部 frame。RVV 分别检查 VLEN=128/256/512。结论属于共享 intrinsic 合同下的 C 级 QCP 部分正确性；不声称硬件指令到合同的精化、任意 VLEN 或终止性证明。

A/Bopt 原版没有修改，无修复变体、无新增条件或公理。原版有限差分未发现等价性反例；没有反例复现项需要登记。

## 条件

- **[VEKTO-C-004]** `0<n<=2^24`，`Init-128n>=INT32_MIN`，`Init+127n<=INT32_MAX`，使用既有裁定，未另行缩小输入域。
- **[VEKTO-C-018]** 输入、输出资源分离。公共比较调用使用两个独立输出，各自初值相同。
- 输入为 `n+15` 个任意已定义 signed-byte cell，覆盖 NEON 尾部可读范围；多出的字节不要求为零。params 非空且内容不读取。
- A 固定 AArch64 路径；Bopt 固定上述三种 VLEN。RVV vsetvl 覆盖共享 `vsl_ok` 允许的选择函数，并未限为 `min(AVL,VLMAX)`。
- 差分编译前提为 `-O2 -DNDEBUG -static -ffp-contract=off`，RVV 增加 `-mcpu=baseline+v`。ledger 钉住前提及工具，门禁核查实际命令。

## 完整主门禁证据

命令：`python3 pkg/proof/check.py --jobs 32 --run-dir runs/gate-final-r2`。

结果：[status.json](runs/gate-final-r2/status.json)：`passed=true`、`partial=false`、`whole_kernel_verified=true`、`rc=0`。

| 证明单元 | 完整接口数 | 最终假设审计 |
| --- | ---: | --- |
| NEON 函数体 | 91 | 通过 |
| RVV128 函数体 | 168 | 通过 |
| RVV256 函数体 | 168 | 通过 |
| RVV512 函数体 | 168 | 通过 |
| 三个公共调用单元 | 各5 | 通过 |
| 三个实际入口 Require 的具体堆 witness | 各1 | 通过 |
| full→undef 资源策略 | 3 | StrategyCheck及假设审计通过 |

每个函数体均装配为实际目标的 `VC_Correct`，核对接口全集后编译。Print Assumptions 只出现外部 STANDARD 白名单项；包内白名单与外部文件逐字节一致。未使用 `addr_of_arrow_field_inv` 或战术级 timeout。

门禁还完成：

- 共享库签名与完整合同文本比较（仅忽略空白），以及签名/Require 变异负对照。
- B1 扫描：NEON 120个VC/496个左侧原子；每种RVV 193个VC/1012个左侧原子；均无重复地址。扫描范围为文本规范化地址上的 points-to/undef-structure 原子，不声称语义别名分析。
- 原版与 lowering 版分别运行 AArch64、QEMU7及QEMU11的三个RVV VLEN，每次666个用例，摘要均为 `66ce3d03237cad6c`。37个长度包括2048、256×VLMAX的相邻点及2^24，6种字节模式、3个初始值。有限差分不代替证明。
- 两类差分均重跑故意将oracle加1的负对照，比较器返回1并报告FAIL。
- lowered 差分执行工具生成头中的 NEON copy 宏及 RVV `qcp_p_copy_*` 原函数体；门禁核对 include、实际调用及无重定义。
- 各 profile 的调用图闭合为33个可达函数/合同，并逐项比较公共调用声明与已证函数体合同。

资源与完整命令见各阶段 status。开发配置jobs8，最终配置jobs32；QCP≤64GiB、Coq≤32GiB，均有有限外层时限。主门禁函数体中最长单个coqc为336.41秒，最大单个子进程RSS约2.48GiB；这不是整机并发峰值。统计摘要见 [verification-summary-primary.json](audit/verification-summary-primary.json)。

## 可搬移性与复跑

包只依赖包内冻结 `impl/`、完整 vendored lowering 工具，以及 ledger 钉住的外部环境。统一库为只读 v1.7.4，钉住 MANIFEST-v174.json、SHA256SUMS-v174 及实际依赖。源码及ledger不写死本 work 的路径；生成物进入 run 目录。

已仅复制 `pkg/` 至 `relocation/pkg/`，在 `relocation/` 下从新空目录运行：

```
VEKTO_REPO=/srv/home/yuechunsun/tools/lean python3 pkg/proof/check.py --jobs 32 --run-dir check-run
```

搬移完整复检已通过：[status.json](relocation/check-run/status.json) 记录 `passed=true`、`partial=false`、`whole_kernel_verified=true`、`rc=0`。统计见 [verification-summary-relocated.json](audit/verification-summary-relocated.json)。两份pkg的ledger及全部封印输入哈希一致，生成物分别从空目录产生。包内 `release_ready` 只表示输入哈希封印，成功结论由上述两次完整运行建立。

## 复用与新写

复用了旧 qs8-rsum 的分块求和与模运算证明思路、c09的门禁/资源/堆witness结构、W13的快速资源战术。统一 intrinsic 合同只引用v1.7.4，没有在包内重定义。没有将旧B0程序定理或旧编译记录当作本次Bopt证明。

新写或实质改造：共同C-004规格、NEON两层循环与尾部mask证明、RVV tail-undisturbed与软件流水不变量、drain/fold/reduction对应、公共调用与实际堆witness、vendored工具和双路径复检门禁。主观估计复用节省约三分之一手写工作，无受控成本对照，不作为实验加速数字。

## 重试记录与需要监督者事项

- v1.7.3最初缺14项intrinsic，按要求停止并提交REQUEST；v1.7.4补齐后继续。旧请求保留历史。
- Zig默认只读缓存改为run内缓存；QEMU7 CPU名改用支持的rv64。未将环境失败当作证明失败。
- 补齐实参绑定、可靠资源策略及内部不变量；大型VC改用线性预处理、显式纯条件和资源消去。未改C可执行内容或入口域。
- 旧编译物因数学依赖重编而不一致，消费者拒绝导入；后续均在固定依赖的新目录冷编译，未扩大假设白名单。
- `try apply`留下开放目标，改为整步关闭才接受；pipeline_init_2脚本变量名修正。首次开发冷编译的rc=1记录保留。
- 首次完整门禁 [gate-final-r1/status.json](runs/gate-final-r1/status.json) 在copy helper名称审计处返回1：RVV实际名为`qcp_p_copy_*`，脚本误写`qcp_copy_*`。修正审计后重新封印，从新目录完整重跑r2，rc=0。未覆盖失败记录。
- 详细开发历史见 [REPORT-development-20261130.md](audit/REPORT-development-20261130.md)。

需要监督者处理的事项：无。主目录及pkg-only搬移完整门禁均已完成；未留待运行的后台验证任务。
