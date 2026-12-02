# qs8-vlrelu / MSG-03c 完成报告（2026-11-12 UTC）

## 结论与完整验收

冻结原版 A 与 Bopt **不等价**。BOPT-004 是真实 XNNPACK init 可达的 +32768 倍率边界：Bopt 将其直接转换为 int16_t，改变了乘积符号。原版不等价保留为主结果；另提交 `[VEKTO-V-候选] BOPT-004` 最小修复。

**修复候选在记录的真实 init 域及分离/可读范围前提下，A 与 Bopt_fixed 在 VLEN 128/256/512 的 C/QCP 精确字节等价完整通过。**

单次空目录运行 `runs/final-msg03c-02`：**rc=0、passed=true、partial=false**。UTC 07:05:55 开始，07:37:37 完成（31 分 42 秒）。本包所需的统一 intrinsic 模型、功能模型、策略、字段证明和完整接口均从源重建，没有复用开发目录的 .vo 或拼接其他候选的成功日志。QCP/Coq 基础库作为记录环境使用，不声称重建整个工具链。

| 单元 | 已检查接口字段 |
|---|---:|
| NEON | 416/416 |
| RVV VLEN 128 / 256 / 512 | 各 145/145 |
| 组合规格 VLEN 128 / 256 / 512 | 各 14/14 |
| 合计 | 893/893 |

七个完整 `VC_Correct` 模块和 22 条资源策略的 typed 模块均通过；Coq/策略阶段 929 个完整记录的命令均 rc=0。Print Assumptions 仅含 STANDARD 白名单条目。全部 intrinsic 差分、原版反例、修复与 lowering/copy/比较函数体重放、合同相等与 72 个变异、B1 门禁均在同一轮通过。

验收状态：`runs/final-msg03c-02/status.json`；完整日志：`logs/final-msg03c-02.log`。结束时另复核 1309 个 pinned 路径、18 个新复制的模型/辅助源和 893 个字段源，全部一致：`runs/final-msg03c-02/end-run-pins.json`。

复现（从 `work/pkg`，run-dir 必须为空）：

```sh
python3 proof/check.py --jobs 32 --run-dir ../runs/<empty-directory>
```

## 原版反例与变体

真实 init 和原 scalar 函数体均在 C/QEMU 中执行。两个 n=1、输入/输出零点均为 0 的反例：

| 输入 | input_scale / output_scale | slope | PM / NM | A 与 scalar | 原 Bopt |
|---|---|---|---|---|---|
| 1 | 128 / 1 | 0.5 | 32768 / 16384 | 127 | -128 |
| -1 | 1 / 1 | 128 | 256 / 32768 | -128 | 127 |

`pkg/variants/` 冻结补丁、修复后源文件和说明。补丁只改两处倍率取负及四处移位前差值反向；原版源码保留。门禁以冻结原版 + pinned patch、`patch --fuzz=0` 生成并逐字节核对变体，再经规则工具 lowering。没有改流水线、VL 选择、mask、内存访问或舍入。

## 证明范围与条件

精确观察前 batch 个输出字节。A 对 Bopt_fixed 证明 VLEN 128/256/512；RVV VL 使用统一库三段关系，未将整个证明固定为 min(AVL,VLMAX)。任意满足合法可读地址范围的输入长度均由循环不变量覆盖，尾部仅枚举 0–7。

- `[VEKTO-C-018]` 输入与输出分离，不覆盖原地调用。分离逻辑合同另显式拥有独立的参数字段资源；结论保留这些内存前提。
- 输入有 batch+7 个可读字节；输出只需 batch 字节。访存范围仅作代码分析，没有保护页实验。
- `[VEKTO-C-候选]` 采用真实 qint8/init 域：两个零点在 [-128,127]，PM 在 [1,32768]，NM 在 [-32767,32768] 且非零。依据固定 XNNPACK 的 tensor 检查、microparams-init 与调用路径，详见 `pkg/spec/DOMAIN.md`。
- `qlr_byte_list` 已由 CharArray.full 推出；sizeof(int8_t)=1 和模 1 为零是类型事实。显式长度上界由正地址与 batch+7 可读范围蕴含，没有另缩小输入域。
- 旧全 int32 参数域、任意硬件 VLEN、完整 operator 动态执行和 ISA 层 refinement 均不属于本结果。XNNPACK 配置中的 NEON u32 没有冒充本次冻结的 A/u8。

`Witness.v` 给出纯域与输出的 Coq 见证，与实际 init 的 case 0 一致；实际 C 调用使用分离、已初始化的数组和参数对象。`Termination.v` 给出循环长度下降引理，intrinsic/库调用返回属于模型边界。

## 工件与门禁

`pkg/spec.c` 实际调用两侧并执行 `pkg/spec/compare_outputs.c` 的逐字节比较函数。同一比较函数体也进入原生重放。规格使用从内核单元提取的完整合同，门禁核对签名、With、Require、Ensure（仅空白归一化），并执行 72 个单处变异与空白正控。

规则工具钉 v1.19.0；本核 C 与旧版生成结果逐字节一致，辅助头仅更新工具版本注释。统一库钉 v1.6（manifest SHA256 c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f），不使用 live worker 的 v1.6.1 合同。使用调用闭包的 17 个 NEON / 15 个 RVV 操作；fresh intrinsic 差分生成 107 个 Coq 数据检查文件。整体原生重放 26 次 × 84 组 = 2184 组，含三种 VLEN、两种 tail 策略、原件、lowering、修复版、真实 copy 体与比较函数体。

完整入口已从空目录重新生成所有 VC，编译统一模型、复用模型、数值与数组引理、策略、全部字段证明和七个 typed VC_Correct 模块，并检查 Print Assumptions 白名单。没有新增公理、Admitted、战术级 timeout 或禁止的 addr_of_arrow_field_inv。B1 使用批准扫描器；它检查 points-to/UndefStructPred 文本地址，不声称数组别名完备性。

jobs=32，coqc 每进程 16 GiB / 外层 600 秒，QCP 每进程 32 GiB / 外层 900 秒；各批顺序运行以容纳 512 GiB 的 Coq 聚合预算。编译前提及工具、脚本、源文件和库哈希均在 ledger；命令与状态在运行目录。

## 复用与新增

复用旧 qs8-vlrelu 的 Numerics/Model、已批准包的合同比较方法、W13 的 fsep_apply，以及统一库模型、原生差分 harness/数据编码器。新增最小语义补丁、统一模型桥接、任意活动前缀/尾部证明、流水线不变量、资源策略、组合规格和完整门禁。复用避免重建舍入与量化理论及库测试框架，估计节省约一半基础设施/数值建模工作；内核控制流与资源证明仍重新完成。

## 重试与需要监督者

- MSG-03b 的修复生成流程疑问已由 MSG-03c 裁定解决；无人工兼容 C 补丁或待签字改写。
- 开发重试修正过 proof 生成器的不存在 pure/aux 名、vsetvl 原生输出中 AVL/VL 的解析、尾部固定值化简及地址表达式。超时仅按未完成记录，不当作反例。
- 显式纯条件证明/资源消去替代昂贵的通用展开；所有成功证明源在最终候选中统一重放，不拼接不同候选的成功日志。
- 首次完整门禁 `final-msg03c-01` 在身份阶段发现共享规则工具升级为 v1.19，rc=1。重新生成审计证实内核 C 逐字节不变、RVV 头仅版本注释变化；辅助头由新版工具重新生成，随后更新 pin。`lowering-v119-audit02` 全部通过。
- 修复变体及有 XNNPACK 依据的条件留监督者最终登记/预审，候选身份不等同于已批准登记。当前没有新的库/工具缺项或需要签字的事项；本轮未测修复性能。

历史报告与包保留于 logs/REPORT-msg03b.md、logs/REPORT-v15.md、logs/REPORT-msg03c-before-final.md 和 history/msg03b-pkg/。
