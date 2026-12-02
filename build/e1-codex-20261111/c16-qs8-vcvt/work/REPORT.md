# c16 qs8-vcvt：原版反例与 BOPT-005 修复变体

## MSG-09b：英文注释和双重完整复跑完成

**本地完整门禁 rc=0；仅复制 pkg 后的异地完整门禁 rc=0。** 两轮均 partial=false、passed=true、kernel_proved=true；各615个实际VC和26项门禁全部通过。原版不等价、修复候选在合同前提下等价的结论不变。

本轮仅把变体注释中的 `[VEKTO-V-候选]` 改为 `[VEKTO-V-candidate]`。变体和 lowering C 文件的非注释 token 完全不变；重新生成的补丁也仅这一条注释标记不同。没有改 kernel 语句、intrinsic 合同、输入域、输出关系、公理或 Coq 证明。变体仍标 candidate，不把注释处理解释为新语义修复或升级审批状态。

从冻结原版重新生成 `pkg/variants/Bopt_fixed-BOPT005.patch`，fuzz=0 应用结果逐字等于变体。用包内钉住的1.18.0工具重新生成全部RVV lowering文件；lowering元数据除 input/output SHA256 外完全一致。新哈希及所有受影响的 ledger pins 已更新，包内旧派生哈希已移除：

- 变体 input SHA256：`05d6f92b3b1a40ef499c909ef050b136785c9283e5992c7b937f662a6d4c9a27`
- lowering output SHA256：`95939ece8a7239bf3e4e3c522626337a4f6f8e039698a2c002d6c2a488f3fa11`

扫描发现原包只有变体、补丁和lowering C三处非ASCII，均已处理。当前pkg内**全部16个C/H/patch文件均为ASCII**；门禁新增 `ascii-submitted-code-and-patches`，两轮均通过。说明文档允许中文；旧文件仅保留在不属于交付pkg的 `history/msg09b/`，准备核对见 `dev/msg09b-prep/audit.json`。

实际命令（work目录执行，两次run-dir启动前均为空）：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir runs/msg09b-local01
python3 relocation/msg09b/nested/site/pkg/proof/check.py --jobs 32 --run-dir runs/msg09b-relocated01
```

第一轮完成并确认rc=0后，仅用 `shutil.copytree` 复制pkg到不同目录层级 `relocation/msg09b/nested/site/pkg/`；未复制work/impl、历史run或开发文件，仅忽略Python字节码缓存。复制前后61个非缓存文件完全一致，记录见 `runs/msg09b-copy.json`。

| 完整门禁 | rc | VC | 用时 |
| --- | --- | --- | --- |
| 本地 msg09b-local01 | 0 | 615/615 | 1766秒，约29.4分钟 |
| 异地 msg09b-relocated01 | 0 | 615/615 | 1737秒，约28.9分钟 |

每轮均重新编译NEON370、三个RVV各76、caller7、compare9、assert1及完整模块，重跑24条策略、50份intrinsic Coq数据检查、9组合同逐字比较、46个变异拒绝、witness、B1扫描、假设白名单和运行后哈希复核。未复用历史 `.vo`，配置32 workers及原有有限外层时间/内存限额，没有战术级timeout。

最终状态分别见 `runs/msg09b-local01/status.json`、`runs/msg09b-relocated01/status.json`。最终核对见 `runs/msg09b-final-audit.json`：原包与异地副本61个非缓存文件一致，所有pins匹配，16个C/H/patch均ASCII，lowering JSON内的输入/输出哈希与文件实测一致。两轮之后只补充了相同的ledger验证元数据，pins map未改变。

两次完整运行均已退出，exit code=0，无本轮重试或未完成事项。未提交Git、未改共享文件；按MSG-09b在此结束。以下保留早期历史记录。

## MSG-05b：可搬移复检完成

**不同路径副本的完整门禁 rc=0，partial=false、passed=true、kernel_proved=true。** 原版不等价与修复候选在合同前提下等价的结论不变。本轮25项门禁全部通过，墙钟1078.1秒（约18分钟）。

监督者报告的根因已修复：

- 存档 `pkg/proof/bridge/bridge.h` 的 canonical header、资源策略引用改为稳定相对路径；`spec.c` 已使用相对引用。
- `generate_spec.py` 先逐字检查存档，再仅在 run 目录生成绑定当前包位置的 bridge；实际 caller/callee 合同逐字比较和变异检查保留。
- `reproduce.py` 从 ledger 读取仓库根目录，移除 `PKG.parents[4]` 的目录层数假设；工具显式使用该根目录。回归与 intrinsic 差分的编译缓存写入 run 目录。
- 启动门禁新增 `relocatable-archived-inputs`，提前拒绝存档 C/header 的绝对 include，并检查 bridge/spec 生成一致性。ledger 不再把历史 status.json 解释为包旁的固定相对目录，所有修改文件已更新哈希。

检查了包内其余文件：没有原包工作目录的绝对路径。统一库、XNNPACK、QCP/Coq/编译器仍是 ledger 钉住的外部服务器环境，不声称将这些工具链打包搬移。三个辅助单元预处理后的完整 C token 与上次成功运行完全一致；没有改 kernel、intrinsic 合同、输入域、输出关系、公理或 Coq 证明。

实际把包复制到不同目录层级：`relocation/msg05b/nested/site/pkg/`，随后在 work 下执行：

```sh
python3 relocation/msg05b/nested/site/pkg/proof/check.py --jobs 32 --run-dir runs/msg05b-relocated01
```

运行目录在启动前为空。本轮从源码重新编译615个实际 VC（NEON370、三个RVV各76、caller7、compare9、assert1）及全部完整模块，24条策略、50份 intrinsic Coq 数据检查、9组合同逐字比较、46个变异拒绝、witness、B1扫描及全部假设白名单检查均通过。

结果：`runs/msg05b-relocated01/status.json`；异地核对：`runs/msg05b-relocated01/relocation-audit.json`。结束后逐文件比较原包与副本：61个非缓存文件完全一致，所有 source/tool/library pins 均匹配；副本及实际调用记录均无原包路径。只补充了 ledger 的成功运行元数据，pins map 保持不变。完整进程已退出，exit code=0。

原始失败复检由监督者报告；修复前文件保留在 `history/msg05b/`。本轮首次异地完整复跑即通过，没有新的阻塞事项。未提交 Git、未改共享目录。以下保留 MSG-03c 的历史语义证明记录。

## MSG-03c 历史完整门禁

**最终空目录门禁 rc=0，partial=false、passed=true、kernel_proved=true。** 原版 A≠Bopt；A 与 `[VEKTO-V-候选] Bopt_fixed` 在列明合同前提下的 C/QCP 部分正确性与精确输出等价已完成，RVV VLEN128/256/512 全覆盖。结果见 `runs/msg03c-final05/status.json`，本轮墙钟 1056.4 秒（约17.6分钟），24项门禁均通过。历史停止状态见 `history/msg03c/REPORT.md`。

## 结论与反例

原始 A≠Bopt 是主结果，反例参数在固定 XNNPACK 初始化域中可达：

| x | izp | multiplier | ozp | A/scalar | 原 Bopt |
| --- | --- | --- | --- | --- | --- |
| 1 | 0 | 256 | 0 | 1 | -1 |
| 1 | 0 | 512 | 0 | 2 | 0 |
| 127 | -128 | 255 | -100 | 127 | 27 |

真实 `microparams-init.c` 翻译单元、scalar-u1 和冻结 kernel 均被执行。L1/L2 依据与固定 XNNPACK 源码位置见 `pkg/cex/L1.md`；A 函数体与 XNNPACK neon-u8 逐 token 相同。实际 runtime 配置选 neon-u32，仅用作参数可达性依据，不冒称执行完整 operator。

`[VEKTO-V-候选] BOPT-005` 已按 MSG-03c 实现为 `pkg/variants/Bopt_fixed-BOPT005.patch` 和修复源码。修复将 7 位移位放回输入差 `izp-x`，采用负 multiplier，并在窄化之前作 16 位饱和加 ozp；保留预载流水线、VL 和控制结构。补丁以 fuzz=0 对冻结 Bopt 重建并逐字比较，然后经规则工具 lowering。没有改原件，也不声称原 Bopt 与修复版等价。

## 证明和门禁

本轮从空目录重新编译支持库、实际生成的全部 VC 和完整 `VC_Correct` 模块，未复用旧 `.vo`。通用 RNU/qrdmulh 算术桥、共同参考列表、RVV 任意尾部与循环拼接、NEON 4/2/1 打包/旋转尾部、caller、实际比较函数体及 witness 均通过。

| 实际单元 | 闭合 VC | 完整模块 |
| --- | --- | --- |
| 原始 NEON A | 370/370 | 通过 |
| Bopt_fixed RVV128 | 76/76 | 通过 |
| Bopt_fixed RVV256 | 76/76 | 通过 |
| Bopt_fixed RVV512 | 76/76 | 通过 |
| caller spec.c | 7/7 | 通过 |
| compare_outputs | 9/9 | 通过 |
| assert adapter | 1/1 | 通过 |

合计615个实际 VC；24条资源策略均经 StrategyCheck 和 Coq 检验。9组实际 caller/callee 声明在只归一化空白后逐字相等，46个变异全部被拒绝，9个空白正控通过。所有实际生成 goal 的 B1 扫描无重复地址告警（扫描边界见下文）。615个最终 VC 假设报告及83个支持/策略/差分/witness报告通过 STANDARD 白名单；没有私有公理。记录见 `audit.json`、`support-assumptions.json` 及各 `FinalCheck.log`。

统一 intrinsic v1.6 的 manifest 钉住为 `c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f`。原 10 项缺失已解决。共享工具 1.18→1.19 漂移被哈希门禁拒绝；现将原 SHA256 完全相同的 1.18.0 副本冻结于 `pkg/tools/rvv_ptr_lower/`，所有 runner 使用包内工具和配置。

本轮在 work 下实际执行（该目录运行前为空）：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir runs/msg03c-final05
```

从 pkg 使用标准入口重放时，选新的空目录：`python3 proof/check.py --jobs 32 --run-dir /tmp/qs8-vcvt-fresh`。不要覆盖本轮历史运行目录。

门禁包括：冻结源码/补丁/库/工具哈希；原版反例与修复回归；fresh lowering 身份；依赖顺序下的 Coq 支持库；StrategyCheck 及策略可靠性；intrinsic native 差分和重新生成的 Coq 数据；NEON、RVV128/256/512 的全部实际 VC 和 `FinalCheck.v`；`spec.c`、实际比较函数体、assert adapter 与 witness；callee/caller 全声明逐字比较、变异拒绝及空白正控；B1 扫描和 STANDARD 假设白名单；运行后身份复核。部分执行不会成功返回 0。

原版和变体的 C/QEMU 回归有 26 个执行配置，覆盖 QEMU 7/11 及 RVV 128/256/512。基本用例为 5 组参数×14 长度；A/修复版另各配置 11,340 个混合字节调用，包含 multiplier=32768、全部字节模式和多个尾长。实际比较函数体也执行相等/单字节差异正负控。native copy 检查 include 工具生成头并执行真实 copy 体，无私有重定义。intrinsic 门禁重新生成并编译 50 个 Coq 数据检查。

## 条件与范围

- `[VEKTO-C-018]` 输入输出分离；caller 两输出分离。参数字段和输入资源保留。
- `[VEKTO-C-候选]` XNNPACK qint8 zero point∈[-128,127]、init multiplier∈[1,32768]，见 L1 引用；不排除任何上述合法反例。
- batch>0、输入为 signed byte 列表；A 尾载要求输入额外 7 个已初始化可读字节。合同列明 64 位地址容量、指针非空和分离资源。内存范围仅作代码分析及合同前提，没有触发实验。
- 证明观察精确输出字节相等，不包含 QC/vxsat 等状态。固定 RVV VLEN128/256/512；不声称任意硬件 VLEN。
- C/QCP 部分正确性依赖统一 intrinsic 合同及 STANDARD 可信基；差分提供 native 对模型的证据，不是编译器/ISA 精化或终止性证明。
- witness 证明实际 caller VC 的全部纯前提和具体输出，真实 C 执行提供实际存储、初始化证据；不声称在任意 ABI 参数下构造 QCP heap witness。
- B1 模板扫描文本同址 points-to/UndefStructPred，不覆盖数组谓词的任意语义重叠；实际 VC 另全部交由 Coq 闭合。
- 所有 coqc 有外层有限时间、32 GiB 内存上限，批配置32 workers；无战术级 timeout、无新增公理、禁用 addr_of_arrow_field_inv。性能未测。

## 复用与新增

复用统一库、旧 qs8-vcvt 的 RNU/表示转换思路和 ByteBridge 部分、c01 canonical prototype→X-C 流程、w22 合同逐字提取器与门禁结构、w18 B1 扫描、W13 `fsep_apply`。结构复用粗估节省约一半准备工作，未做受控时间测量。

新增修复补丁、真实 init/完整源函数体回归、通用共同输出模型、循环/数组/尾部证明、经 StrategyCheck 检验的资源策略、实际 VC 编译与模块组装、完整 fresh runner、严格假设/合同/变异审计。未沿用旧私有 intrinsic 合同。

## 重试与监督者事项

早期 msg03b 证据保留原错误和 partial rc=3：输出文件名、Zig target、文件/目录重名、旧模型 min 顺序均已修正。旧第5组 m=32768 涉及原 Bopt 负数左移，不作最终反例依据；最终原版用32767，修复回归仍覆盖32768。

本轮开发重试围绕实际公式诊断：typed register address 用允许的 eval_addr/congruence 化简；delta 化简补 beta；`sep_apply` 大目标改为复用 `fsep_apply`；尾部 proof 保留 canonical 展开形式供长度引理匹配；caller 的参考列表长度在 frame 抽象前证明。没有删义务、缩域或以公理替代失败项。各开发选择运行均保留非零 partial 状态。

整包预跑 `msg03c-full01` 在补齐尾部支持库后主动停止，其 stale 支持库不作为最终证明；`full02` 被共享工具哈希漂移拒绝；`full03/full04` 主动停止以完善包内工具冻结和实际编译目标的审计/命令记录。intrinsic 镜像里的历史 crosscheck 源码不被错误计为新编译结果。

无需新的工具/库/用户签字裁定。监督者最终需审阅 BOPT-005 变体及有源码依据的候选条件；这不是继续工作的阻塞。没有单次预计超过2小时的命令。只写本 work，未提交 Git，保留共享仓库无关改动。

最终运行进程已退出，exit code=0；没有遗留本 worker 的验证命令。原始 impl 与无关共享工作保持不变，未提交 Git。
