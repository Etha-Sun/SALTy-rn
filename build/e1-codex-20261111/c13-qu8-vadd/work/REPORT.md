# C13 qu8-vadd-minmax：MSG-03c 交付报告

**原版 A 与 Bopt 不等价，主结果为 BOPT-003 的实际 C/QEMU 反例。V-003 修复变体在 C-003、C-018 及已记录可读范围条件下，与冻结 A 的逐字节输出等价；VLEN128/256/512 的完整门禁全部通过。**

只复制 pkg 到另一目录后的空目录运行 `runs/final-relocated01` 返回 **rc=0、partial=false、passed=true、kernel_proved=true、pending=[]**；154项门禁检查全部通过，798项实际C VC和174项策略字段关闭。墙钟2928.76秒（48.81分钟）。结论包括合法负乘数路径，不复用早期正参数域的证明结果。

## 验收命令与包边界

交付包为 `pkg/`。按最新共同要求，只复制此包到 `delivery-relocation/pkg/`，从独立空目录执行：

```sh
python3 delivery-relocation/pkg/proof/check.py --jobs 32 --run-dir runs/final-relocated01
```

日志：`logs/final-relocated01.log`；机器状态：`runs/final-relocated01/status.json`。两份包的相对路径和文件哈希应完全一致。已配置的外部工具根仍为 `/srv/home/yuechunsun/tools/lean`；新 clone 不是完整证明环境。原版、补丁、模型、生成器、策略、工具1.18均在包内；外部 v1.6 库和服务器环境以哈希固定。

最终门禁要求 798 项实际 C VC：NEON 152×3、RVV 100×3、comparator/spec 14×3，以及六组共174项策略字段全部关闭，并编译每个完整接口、逐字段执行假设白名单检查。任何部分运行或失败都非零，不能拼接不同候选结果。完整门禁还重做原版反例、修复回归、两侧 intrinsic native/Coq 差分与观测位负对照、合同逐字比较和变异检查、调用闭包、普通 C token 比较、B1 扫描、真实比较器函数体执行和非空见证检查。

## 原版反例与修复

harness 实际执行固定 XNNPACK 原 init、scalar-u1 函数体、冻结原版 kernel 和工具生成 copy 宏体。最小非空见证 batch=2、输入均 `[0,0]`，Az=1、Bz=Oz=0、Ma=Mb=1048576、Sh=20、clip=[0,255]：A/scalar 输出 `[0,0]`，Bopt 输出 `[255,255]`。不同乘数的负结果及正值截断反例也保留。三种 VLEN 的默认及全1尾部策略均复现；原版与批准 lowering 的输出一致。

`pkg/variants/Bopt_fixed-saturation.patch` 在冻结 Bopt 上 fuzz=0 应用，重建文件必须逐字等于冻结修复源。V-003 取消 ozp 提前融合，恢复 signed 饱和截窄、饱和加输出零点、max0，再进行 unsigned 饱和和范围 clip；四处循环同步处理，保留等乘数优化。修复后再用批准的1.18工具 lowering，未手改兼容 C。负 shift 路径同步了修复，但不属于本案有效 init 合同，不扩称对任意非法参数安全。

最终回归有12组原 init 参数×15长度，每份程序执行180次调用、检查794820个输出 lane；每组含65536种 byte 输入对。包括负 b、负 a、双负等乘数、不对称负大乘数、不同零点和 clip。有限执行证据之外，全域结论来自实际 C VC 的闭包。

## 条件与适用范围

- `[VEKTO-C-018]` 输入、输出及参数对象按分离逻辑合同持有，不覆盖原地调用。正 batch，每侧输入 n+7 byte 可读，输出 n byte 可写。padding 来源于冻结 NEON load 模式及 XNN_EXTRA_BYTES 的调用者约定，只做源码分析。
- `[VEKTO-C-003]` 证明采用有效 init 的矩形超集：Ma/Mb 都在 [-2²¹,2²¹]，Sh∈[12,30]，Az/Bz/Oz/Lo/Hi∈[0,255]；stored Bias 为任意 int32，未使用且保留。没有附加乘数与 shift 相关性来缩小范围。Shift12 是原 assert 的保守下界，不声称实际 scale 会生成该端点。
- `binary-elementwise-nd.c:45–57,196–202` 表明 subtract 复用 qu8-vadd，并对 scale 取负、以两种顺序初始化。因此证明明确包含两侧的负乘数。旧正乘数候选属于中间证据，最终门禁不复用它们的 .vo 或结论。
- `[VEKTO-V-候选] V-003` 供监督者预审，MSG-03c 已授权先实现并继续证明，无需用户签字。padding 来源和 init 范围详见 `pkg/proof/L1-REACHABILITY.zh-CN.md`。没有待签字的 QCP 人工兼容改写。

结论限于 VLEN128/256/512 的 C/QCP 模型和统一 intrinsic 合同。QCP 本身检查部分正确性；源循环减8或减正 VL 的数值下降事实另已编译，不声称已有操作语义层总正确性定理、任意硬件 VLEN 或编译器到汇编 refinement。`SpecWitness.v` 证明公开纯前提和输出，C harness 提供真实独立缓冲区，未伪称构造了 QCP 抽象 heap。operator 路径为源码分析，native 是 init→冻结 kernel 的直接调用；AArch64 当前 config 的同族 u32 tile 不等于冻结 E1 u8 tile，未声称完整 operator 分派已执行。

## 复用、新增与假设

统一库固定 v1.6，SHA256SUMS 的 SHA256 为 `c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f`，每次校验发布清单全部文件。复用现成 intrinsic 模型/合同、DT生成器和原生测试；从 W22 复用合同 token 比较、变异框架和 B1 标量/struct 扫描，参考其 status、空目录和 witness 门禁结构。旧 qu8 包的数学/规格结构仅作设计参考，未继承旧 intrinsic 合同或旧验证结论。

新增量化界、带符号32位模运算解码、饱和组合、列表与 little-endian packing、NEON 8/4/2/1尾部、RVV任意有效VL前缀、内存 byte 取值等闭合 Coq 引理，29条资源策略与实际 C VC 证明，以及数组 B1 扫描补充。`c13_bytes` 仅为循环不变式事实，在入口从既有 UCharArray 推导，没有新增公开 Require。字段地址只使用允许的正向一致性事实，禁止 `addr_of_arrow_field_inv`。没有新增 intrinsic 合同、公理、Admitted 或战术级 timeout。

复用避免重做 intrinsic 模型和差分基础设施；粗略估计省去约1/3的基础设计工作，仅为低置信规划估算，非测量结果。性能未测，token/API费用不可观测，由监督者汇总CLI usage，不记为零。

## 重试与环境

完整记录保留在 `runs/`，历史报告在 `history/REPORT-before-final-gate.md`。主要修正包括：用实际 VC 公式定位数组地址和 struct 字段正规化；保留 sublist 和库函数抽象以避免 cbn 过度展开；NEON尾部按4/2/1实际store顺序连接；C余数使用 Z.rem 到 Z.mod 的有条件桥；带符号系数使用32位模乘而非正系数捷径。不同 fresh 模型目录严格配套，不混用 .vo。

正参数域的 NEON512 最终接口曾遇180秒外层时限，原失败记录保留；同源900秒重放通过。交付门禁全部 coqc 使用有限900秒外层上限、16GiB/进程、jobs32，总预算512GiB，不使用 Coq timeout 战术。共享规则工具更新至1.19后，包内固定原已批准1.18的原始Git字节（哈希与原 ledger 完全相同），没有修改工具代码。各命令预计均小于2小时。

原始 A/Bopt/harness 字节未变；只在本 work 写文件，没有 git提交，未读取工作树 kernels/target/*.c。最终包运行前后均验证源码和外部依赖哈希。B1 为文本地址检查，不是完整别名判定器。

## 监督者复核

请预审 V-003 候选及有源码依据的 padding/init 条件。当前无待裁定的新公理、缺失 intrinsic、工具规则或人工兼容改写；这不是继续执行的许可请求。完整验收已结束，无执行阻塞；候选登记和研究边界供监督者统一复核。


## 最终空目录重放结果

`runs/final-relocated01/status.json` 为唯一最终验收记录，命令为上面的搬移包入口。完整日志见 `logs/final-relocated01.log`。包内70个交付文件在两份包中哈希相同（运行生成的 Python cache 不计入交付源码），运行前后包源码、工具链和 v1.6 清单均未变。

| 单元 | 实际 C VC | 结果 | 门禁步骤墙钟（秒） |
| --- | ---: | --- | ---: |
| NEON128 | 152 | 完整接口与假设检查通过 | 378.64 |
| RVV128 | 100 | 完整接口与假设检查通过 | 142.72 |
| NEON256 | 152 | 完整接口与假设检查通过 | 405.71 |
| RVV256 | 100 | 完整接口与假设检查通过 | 164.57 |
| NEON512 | 152 | 完整接口与假设检查通过 | 509.52 |
| RVV512 | 100 | 完整接口与假设检查通过 | 153.77 |
| 规范128 | 14 | comparator/equivalent 通过 | 26.89 |
| 规范256 | 14 | comparator/equivalent 通过 | 29.25 |
| 规范512 | 14 | comparator/equivalent 通过 | 28.82 |

六组策略可靠性各29字段且白名单通过。NEON intrinsic fresh 差分101.96秒，含2个按预期失败的观测位负对照；RVV463.68秒，含6个按预期失败的负对照。上述负对照的非零返回是门禁要求的成功条件，不是被忽略的证明失败。三个 profile 的合同逐字比较、每侧12个独立变异、正向空白对照、完整调用闭包和普通C token比较均通过。B1 标量/struct及数组扫描未发现所检查的重叠模式，扫描边界如前述。

本次最终候选一次空目录完整重放成功，没有恢复、跳项或拼接；开发阶段失败与重试保留原始记录。交付后重放必须换新的空 run 目录，不能覆盖本次状态。性能和精确API费用仍未知。
