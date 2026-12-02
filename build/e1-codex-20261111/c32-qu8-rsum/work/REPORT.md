# qu8-rsum E1 最终报告

2026-11-30；分支 vekto。结论：**完成。在公开内存合同下，冻结原版 A 与最终 Bopt 对 VLEN128/256/512 等价，观察值为 `(Init + sum(input[0:batch])) mod 2^32`。** 未修改 kernel、无修复变体、无新增公理、无额外数值输入限制。

结论范围是统一 intrinsic v1.7.4 合同及 QCP C-shim 模型下的偏正确性。来源 C 到 shim 依赖已钉住的规则工具；native/QEMU 回归是有限证据，不能替代独立的 lowering 语义保持证明或 ISA 层程序定理。没有把旧 40-kernel 或历史 Sail/RVV 结果计为本次证据。

## 最终验证

以下两次均从空运行目录生成。第二次只复制 pkg 源文件，未复制任何本包的已编译 Coq 证据。

| 运行目录 | jobs | rc | partial | whole_kernel_verified | 时长 |
|---|---:|---:|---|---|---:|
| [gate-cachefixed-final](gate-cachefixed-final/status.json) | 32 | 0 | false | true | 615.8 s |
| [relocated-cachefixed/run](relocated-cachefixed/run/status.json) | 32 | 0 | false | true | 577.2 s |

在当前 work 执行的完整命令：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c32-qu8-rsum/work/gate-cachefixed-final
VEKTO_REPO=/srv/home/yuechunsun/tools/lean python3 relocated-cachefixed/deep/pkg/proof/check.py --jobs 32 --run-dir /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c32-qu8-rsum/work/relocated-cachefixed/run
```

交付入口为 [pkg/README.zh-CN.md](pkg/README.zh-CN.md)、[pkg/proof/check.py](pkg/proof/check.py) 和 [pkg/ledger.json](pkg/ledger.json)。主包与异路径副本在两次运行后仍为相同的 98 文件，运行末尾文件清单及哈希检查均通过。ledger SHA256：`22f3fa381dcd6c1710f7dcf70d89660181327169bbb9896213302ed0d75b3223`。

每次完整运行均通过全部18项门禁：

- 全新生成并编译 **663 项 C 义务**：NEON 105；RVV128/256/512 各158；组合 wrapper 与具体 C 调用见证各28，共三个单元。每个单元都实现生成的 `VC_Correct`，随后检查每个完全限定的证明及四条策略的 `Print Assumptions`，无未知假设，未出现 `addr_of_arrow_field_inv`。未编译自动生成的 Admitted 证明桩。
- 四条资源匹配策略均有编译通过的可靠性证明；另有允许的 VF 选择非空见证。具体 C 见证构造16字节输入与两个独立输出，调用公开组合函数；params 与输入别名，不附加 params 字节所有权。
- 原版与 lowering 后程序的 QEMU 差分各轮均重跑：14配置 ×1020用例，实际执行工具生成的 copy 体。含 VLEN128/256/512、默认与全1尾部策略、2048及252向量分块边界、全255和随机模式、任意代表性 Init 及32位模回绕用例；每个结果另与标量 oracle 比较。两轮输出摘要相同：`25643082c298e0b4e6dc46c7d2951b71d02a7fbae2e1dc038a7190a850c0d58c`。这是有限回归，不单独承担全输入证明。
- intrinsic 签名和合同与统一库逐字相等，实际调用的每份合同均有变异拒绝检查；公开 kernel 合同与函数体所证合同匹配，调用闭包审计通过。差分检查真实 include 生成的头与 copy 体，未自行重定义 copy。
- 官方 `w18-qcp-byvalue-audit/work/tools/scan_goal.py` 扫描七个 goal：1010个定义、4504个 LHS points-to 原子，重复地址项0。见两轮 [B1扫描日志](gate-cachefixed-final/B1-scan.log) 和 [异路径日志](relocated-cachefixed/run/B1-scan.log)。扫描器按地址文本检查其支持的 points-to/UndefStructPred，不覆盖所有数组谓词；同时使用工具的指针形式 lowering、统一合同和完整分离逻辑证明。
- 冻结源码、整个 vendor 工具、库 manifest/校验和、主要 QCP/Coq/ISA 工具及实际 gcc/Python/timeout/prlimit 身份均核对。编译命令检查 `-O2 -static -ffp-contract=off`，断言未禁用。完整命令和资源快照保存在各轮 status/log 中。

## 合同条件与变体

采用用户已定的 **[VEKTO-C-018] 输入输出分离**。batch 为正的合法 size_t；input/output/params 非空；有合法、已初始化的输入与 uint32 输出对象。公开合同统一要求输入可读范围为 batch+15 字节，用于覆盖 A 的尾部16字节载入（冻结 A:44–48）。只做可读范围代码分析，未做保护页实验。组合函数使用两个独立输出对象，初始值相同。

结果覆盖全部 uint8 输入值、全部初始 uint32 值及标准无符号模回绕。没有添加计数上界或“和不溢出”前提。A 的 uint16 lane 最大65280；Bopt 主块每路至多63次累加、余块至多251次累加，相关上界在模型中证明。RVV VF 覆盖统一库允许的选择，尾部 lane 任意；硬件 VLEN 仅限本次检查的三种值。

params 只被检查非空，不被解引用，故已移除旧合同中不必要的 Tag/params 字节所有权。没有要求 params 与输入分离，也不声称 params 与输出别名时其所指内存不随输出改变。无 [VEKTO-V] 变体；未找到原版数值反例。

## 复用与新写

直接复用统一库的 NEON/RVV 合同、Coq 模型及辅助引理，整体冻结获准的 rvv_ptr_lower 工具；参考 c14/c10 与 E3 模板的门禁结构，复用旧 qu8-rsum 的模和观察关系及前缀分解思路。没有复用旧 intrinsic 合同或将 B0 定理当作 Bopt 证明。

新写 kernel 注解与生成器、模和/窗口/pairwise/mask/RVV流水功能引理、各剩余义务的证明、四条可靠策略、组合 spec 与调用见证、原版和 lowering 回归以及完整可搬移门禁。循环与流水证明以新写为主。复用节省时间粗估约三分之一，仅为主观估计，未做从零实现的对照测量；token 成本不可观测，未记零。

## 重试及需要监督者

v1.7.3 的8个缺项由 v1.7.4 补齐，历史请求已标解决，无待补 intrinsic。早期注解、资源匹配和数学调试详见 [开发记录](REPORT-DEVELOPMENT-20261130.md)。其中包括未声明窗口 ghost、误用载入合同参数、未保留 join 的活动局部变量，以及 C 的 Z.rem 与数学 modulo 区分。

四路主块在证明末尾展开大表达式曾超时，改用 remember 保留已经证明的归约关系。首次完整尝试 gate-174-first 在 RVV128 得157/158，因2*N/3*N常量化晚于地址化简；提前常量化后局部通过，再完成其余 VLEN 和 spec 开发检查。所有旧失败目录保留。

gate-174-final 曾整轮 rc=0，但 Coq 的工作目录为包目录，运行更新了包内 .lia.cache；异路径身份检查因而失败，该轮未作为最终搬移验收。已把编译工作目录改到运行目录、从包中移除缓存，并新增运行末尾文件不变检查。随后以上两次最终运行均通过，证明正文与冻结 C 内容未因缓存修正改变。

当前无需监督者裁定的阻塞，无人工 C 兼容补丁、未批准修复、未证明的新条件或新增公理。仍需按项目流程独立复检。开发 jobs=8，最终 jobs=32；QCP上限64GiB、coqc上限32GiB，有限外层 timeout，无 Coq 战术 timeout，资源通过 Python记录。两次最终运行及开发进程均已结束。未 git commit，未写 work 之外的项目文件，未修改无关工作。
