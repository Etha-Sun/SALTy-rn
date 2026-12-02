<!-- MSG44-BEGIN -->
# MSG44：当前 cursor 目标每路 2825/2833、2825/2833；整核仍未闭合

**原版 NaN 位不等价仍为主结果；GEMM 条件版与公共调用链尚未闭合。** 已完整读取 MSG44 和共同说明，并依 wp-kernel-closure 核对新原生公式、依赖与实际审计。未执行 QCP，未启动、读取、轮询或修改监督者的 RVV512 运行目录。

监督者完成的当前128/256完整生成均 qcp_rc=0，耗时 41642 / 41713 秒。对应 unit SHA 分别为 `969b2f116e117d22b723edae02ca1b73f8e4ac3456bd0c9efb0ffda830538949`、`118d008a51fe5a771cb45a3e6822764a497ff69c64664064047629e0f812fd11`；实际 raw SHA 为 `c98347ec889547f0af85593b1a559d66c2f0245d3e1d00c01631ebb8cce545b7`、`96fbb9ffdd5cfc595c7b9fe5898ed0e98ba7ebc5bf927a487699db31b4d5293f`。

| VLEN | 当前原生字段已证明并独立审计 | pending | 旧代证明计数 |
| --- | ---: | ---: | ---: |
| 128 | 2825/2833 | 8 | 0 |
| 256 | 2825/2833 | 8 | 0 |

每路 2833 个实际字段、5424 个定义。相对 MSG42 字段 ID 无增减；每路 1256 个定义改变、776 个字段受影响，只作定位，不据此传递证明。新 bundle 为 `pkg-gemm/proof/reuse-rvv-gemm/cursor-192/manifest.json`；逐项 `fields/pending`、原始 unit/raw、证明源、执行与独立审计来源均在包内。630/630 新传输/布局/签名/eq_refl 定义绑定模块通过，原始 VC_Correct 签名逐字保留。

## 已完成的当前目标

每路重点 ready 四项 115/219/313/397、output-close 十项 49/53/57/61/163/167/171/267/271/361、游标 entail8/22/36/50 全部正向证明并独立 STANDARD 审计。bias entail2/16/30/44、全部 native non-pure partial_solve、主/尾循环初始化、尾 bias、输出游标推进也已闭合。没有把旧代 2509 个证明常量导入新字段；只提取 tactic 文本，在当前类型上重新 coqc。

数学修复包括：显式引入 EntryFacts 的精确 VSL 引理；保留并证明 packed-prefix / 深度 / 64 位游标界；对 store_ptr 的指针数值和数组地址证明等式后统一；数组末端的 uniform 状态向较短表达式归并；将向量载荷作为 checked remember 的共享项以控制资源匹配。复用了既有全部模型、24 个数学/战术支持模块及大部分旧 tactic，新增工作集中于实际新目标的归一化和资源匹配；约八成基础设施复用。检查过的 packed_fma_at 数学组合引理随正向字段源码归档；它单独通过不增加任何原生字段计数。

所有计入字段均在当前 unit_goal 类型上重新连接，并在独立编译的审计模块中执行 Print Assumptions / STANDARD 检查。每个 coqc 32 GiB、有限外层 timeout，jobs32；未引入新公理、禁止引理或战术级 timeout。A 及批准 IGEMM 的历史完成状态不变。

## 展开循环：实际入口关系缺口

主展开 entail4/18/32/46 的两个原生分支，以及尾展开 entail11/25/39/53，合并 Assert 要求 `c_pre<>0`、`mr_pre=MR0`、`nc_pre=N0`、`a_pre=BA0` 等入口参数关系。当前深度 Inv 的前提没有保留这些入口关系。原生分支中的 c_pre 除 forall 绑定外不参与前置条件/堆，却在后件中要求非零。这不能靠更长 timeout 或 FMA 数学引理补足。

`runs/msg44-missing-entry-packet04` 给出四个 MR 主展开字段共八个分支的检查过的投影，并用 eq_refl 绑定到原生定义：若分支成立，把未约束的 c_pre 取为 0，会迫使该分支原前置堆推出 False。独立审计 `runs/msg44-missing-entry-packet04-audit` 已通过全部 12 个投影/定义绑定及 STANDARD。它们是诊断，原生正向计数为 0；未构造非空堆见证，不能称作原始 C 反例。按字段和分支记录的入口关系清单见 `runs/msg44-origin-link-inventory01.json`。

标量 FMA entail6/13_1/13_2 及每 MR 对应字段的前提保留了入口关系。当前剩余项以 `runs/msg44-pending-packet01.json` 和 bundle manifest 为准；失败或超时没有被当成反例，也没有用未闭合字段构造 VC_Correct 或公共调用者证明。

## 独立注解候选与需要监督者的长运行

已准备 `pkg-gemm/proof/gemm-entry-context-msg44/`：仅向 24 个私有 Inv 加入入口参数与既有逻辑快照的十个身份关系。每个关系已存在于函数 Require；候选使用 @pre 保留入口值。运行时 C tokens、公共 With/Require/Ensure、统一 intrinsic、数学模型和 C-017b/C-018 均逐字保持；原 MSG41/43 目标及 MSG42/44 当前证明未覆盖修改。

128 新候选 unit SHA：`67fabc56fc0a2aab08a5932dfa387368844fbefa259c5bb632960c110848b0bf`；256：`db8a2165601d55c059acd19cd7dbfcab6f890c557230c6353bb3cbcc2efa9304`。两份 prepare-only 已通过，状态明确 qcp_executed=false。预处理与生成器/源码身份、192 GiB/43200 秒完整命令已核对；尚未经过 QCP 解析/完整生成，新增 Inv 的初始化/保持尚未证明，候选新字段分母未知，正向证明计数为 0。它不是已验证修复。

当前完整生成实际耗时约 11.6 小时，超出 worker 单命令 2 小时限制；按共同要求将新候选完整生成交监督者。`runs/msg44-entry-handoff01.json` 与候选 `handoff.json` 保存完整 argv、预检 SHA 和 executed=false。请先审阅入口缺口与注解，再分别执行下面两条命令；只涉及128/256：

```sh
python3 pkg-gemm/proof/gemm-entry-context-msg44/prepare_units.py --jobs 32 --vlen 128 --do-while-normalise --vl-context --lowering-dir runs/msg43-supervisor-rvv128-cursor01/r58-lowering --run-dir runs/msg44-supervisor-entry128-01 --memory-gib 192 --seconds 43200 --supervisor-long --execute
```

```sh
python3 pkg-gemm/proof/gemm-entry-context-msg44/prepare_units.py --jobs 32 --vlen 256 --do-while-normalise --vl-context --lowering-dir runs/msg43-supervisor-rvv128-cursor01/r58-lowering --run-dir runs/msg44-supervisor-entry256-01 --memory-gib 192 --seconds 43200 --supervisor-long --execute
```

完整生成后必须在独立新代重新 import → support → transport → reprove → audit，再闭合 VC_Correct 和公共 C 调用链。当前 2825/2833、2825/2833 不能直接转成候选的证明计数。512 当前任务继续由监督者管理。

## 完整性、搬移与重试

冻结检查 `runs/msg44-frozen-check01.json`：批准 IGEMM 11733 项、MSG41 903 项、MSG43 1098 项、MSG42 旧归档 17246 项全部 SHA 一致。批准 IGEMM ledger SHA 仍为 `6c9c9a246531d5f34de471570432c5916c536621aba3d1f03f6a4954211bdfae`；当前冻结目标清单 SHA 仍为 `3996c68e7f9d9694b35376da348df5de4aa8d421cf7c187932f27ea298a6ca5a`。

`runs/msg44-archive-check02` 与 `/tmp/c03-msg44-portable02/cursor-192` 的 `runs/msg44-portable-archive-check02` 检查通过 20136 个源文件/证据 pin，均 rc3、partial=true、coq_replayed=false。此处搬移检查验证部分源码包与已经执行的证据一致性，没有声称搬移后重编译全部 Coq，也不是完整门禁 rc0。新工作没有把未完成整核接成成功分支。

重试保留：首次重放驱动工作根误取 dev，在任何 Coq 前退出；修正后重放。256 原批量的四个资源字段 78/80/82/84 因并发负载超时，独立 600 秒预算重跑全通过并审计。资源的初始 HP 直接应用因缺少被 frame 的栈单元未能匹配，后改用实际算术与资源归一化；数组 uniform 方向错误的旧尝试保留八个超时，修正后两路八项全部通过。FMA 的存在量词标准 Exists 简化过重，改为 checked rexists；若干 Ltac 模式/局部名字与闭合常数形式问题均保留失败日志。标量 FMA 已在补足整除事实、统一除法内闭合常数形式后全部正向证明并独立审计；尚余 8 个展开入口字段，不能用部分诊断替代正向证明。

本轮不运行 QCP；所有 worker 自有短任务的最终状态另见 `runs/msg44-final-status.json`。完整 kernel、公共 caller、完整新代冷重放与最终门禁仍未闭合。

<!-- MSG44-END -->

<!-- MSG33-BEGIN -->
# MSG-33：完整 R58 IGEMM 目标的实际证明；GEMM R58 长运行交接

**原版 NaN 位不等价反例仍为主结果；条件版整核和 caller 尚未闭合。** 已完整读取 MSG-33 与共同说明，并使用 wp-kernel-closure 流程核查实际公式、依赖和独立假设。下面是新 R58 一代的计数；旧 MSG31“分母未知”已由监督者完整输出取代。保留历史报告供追溯。

## IGEMM：949 个实际字段，严格复用与新证明

监督者 `runs/msg31-igemm-rvv{128,256,512}-r58-supervisor-long01-12h` 均 QCP rc0；wall 分别为 9533.98 / 9554.61 / 9548.15 秒。每种 VLEN 都有 **949** 个真实导出字段：134 safety、39 entail、648 partial（357 resource / 291 pure）、127 which、1 return。unit SHA 与已冻结 R58 输入一致。此处计数不沿用旧 do-loop 的 891 分母，也不把日志中的局部 SUCCESS 当作通过。

| VLEN | 新目标已证明并独立 STANDARD 审计 | 待证 | 待证 entail / resource / pure |
| --- | ---: | ---: | --- |
| 128 | 949/949 | 0 | 0 / 0 / 0 |
| 256 | 949/949 | 0 | 0 / 0 / 0 |
| 512 | 949/949 | 0 | 0 / 0 / 0 |

源工件和逐字段清单：`pkg/proof/reuse-rvv-igemm/r58-33/manifest.json`。包含新完整 raw/unit、仅补 Layouts import 的目标、实际证明源码、依赖和独立审计记录；不打包 .vo。`pending` 列出每一个未闭合实际字段；没有 safety、which 或 return 被漏算。

**每种 VLEN 只有 151 个旧已证字段允许直接复用。** 已逐一比较完整原始 `Definition` 块（含名字、空白），并递归检查所引用的本地 helper 块逐字节一致；每个导出还由 Coq 对新实际类型重新检查，独立 Print Assumptions。归档器和包内重放器都重算这个条件。SSA/RHS 归一化只用于寻找可重跑的战术模板，不转移证明状态；其余字段全部重新执行证明，不导入旧实际字段常量。旧 corrected02 的 852/891、853/891、853/891 仅属历史一代。

新证明主要处理地址分组、有效权重前缀、字节/元素索引和堆帧。保留向量值共享，只替换标量别名，避免展开完整 FMA 项。零输入出口先用既有 `EntryFacts.rvv_zero_entry_vec` 推进深度，再用原夹紧引理；没有添加公理或条件。复用全部 39 数学模型、官方合同、策略和旧支持引理，约八成基础证明/前端代码直接沿用；每种 VLEN 可直接复用的资格上限为 151/949；实际导入旧字段常量分别为 151 / 137 / 137 项，其余 2422 项重新证明，不能混称已证明比例。

本代 RVV IGEMM 的 949 个实际字段已全部闭合：FMA 四步/单步更新、循环入口、零输入跳过、尾循环交接、非零输入出口及完整/尾块游标推进均已证明并独立审计。完整 VC_Correct 接口源码已随包生成，编译结果以搬移状态为准。Coq 失败或外层超时均保留，不称为反例。本代 pending 为空，见 `runs/msg33-pending-packet/status.json`；历史失败、公式诊断和重试保留在各原始 runs 目录。本结果不替代其余 A/GEMM 目标、整对 kernel 和 caller 的闭包。

## GEMM：同形 do-loop 已由批准的 R58 改写

GEMM 原版有四个尾部 do-loop，走用户指定的 R58 路线。钉住的规则工具 v1.23.2 自动产生 **12 次 R58 编辑**；无手工运行时代码改写。新工具关闭 R58 时 GEMM lowering 与旧版 **字节相同**，SHA 为 `ec33ee92448fccd6ceaf64235ee5f469d7ee7779e5bf0b91baa97174f1956803`。默认旧注释生成器仍逐字节产生既有单元。24 个 Inv、8 个展开入口合并 Assert 和 30 个 store 注释保留；尾部 Inv 移到 while(1) 头并保留入口正计数事实，公共 Require/Ensure 未改变。

新 lowering 驱动为 `pkg/proof/prepare_gemm_r58_original.py`；三个候选、固定 SHA 在 `proof/candidates/gemm-r58/` 与 `proof/gemm-r58-generation-targets.json`。ledger 钉住工具、开关、lowered/unit SHA；预检全部为 prepare-only，不声称执行完整 QCP。

同预算切片结果（每进程 64 GiB，1800 秒，jobs32）：

| 切片 | QCP rc | wall 秒 | 峰值 RSS KiB | 限定 |
| --- | ---: | ---: | ---: | --- |
| case3 主展开循环，R58 单元提取 | 0 | 1076.66 | 12191556 | 与先前 merge 切片字节相同，本切片没有 do-loop |
| case3 完整尾部，原 do | 124 | 1801.91 | 7494704 | 包含两层 k 循环及三行输出，未产生完整目标 |
| case3 完整尾部，R58 while(1) | 124 | 1801.58 | 7466472 | 同入口和 post，未产生完整目标 |

旧主切片 merge 的 RSS 为 12191336 KiB，本次相差 220 KiB；旧无 merge 为 16933248 KiB/超时。尾部两次都超时，约 0.38% 的采样峰值差不能证明完成同量工作时的内存下降，更不能推断解决了整核 64 GiB 问题。详见 `runs/msg33-gemm-r58-comparison.json` 和包内去除工作目录绝对路径的副本。未重跑或修改监督者三份 rc139 长任务目录。

## 搬移、完整门禁与边界

`proof/replay_r58_igemm.py` 从源码编译新实际证明并逐项独立检查精确类型与 STANDARD；它校验所有模型、旧依赖及新模块的源码 SHA。`proof/check.py` 已在旧 corrected02 重放之后接入此入口；继续保留 partial / formal_complete=false，绝不将诊断成功变成完整等价。

搬移源码复检已通过：先在 portable02 从源码编译旧快照的字段模块；其 600 秒外层超时项保留原失败记录。portable03 逐字节核对相同 raw/unit、所有旧模块源码、依赖和工具状态，复用本轮已编译的 2834 个同源模块，重新编译 22 个模块（18 个新增 FMA 字段、3 个完整 VC_Correct 实例及未变源码的超时重试），再对全部 2847 个最终实际字段重新执行精确类型和 STANDARD 审计，均通过。新字段源码从搬移后的 pkg 读取；没有打包 .vo。不能把该两阶段同源编译说成第二阶段所有字段都重新编译。工作区完整接口预检也为 3/3。6 个 Layouts/目标定义模块在独立 prepare-goals 阶段已从搬移源码编译，后续仅在原始目标、单元、定义源码和依赖状态全部相同后复用；没有借此复用字段证明状态。超时字段的同源重试用时 591.48 秒、coqc rc0（预算 1200 秒），原 600 秒 rc124 记录保留。

本轮搬移状态和最终计数见 `runs/msg33-final-status.json`、`runs/msg33-final-integrity.json`。原版 A/Bopt、数学/库源、C-017b/C-018、两个已签字 NEON 兼容补丁和官方 intrinsic v1.6.6 未改变。未引入战术级 timeout；每个 coqc 有有限外层时限及 32 GiB 上限。新源码重放默认每个 coqc 1200 秒；一次搬移编译曾在 600 秒触及外层时限，最终按源码/完整依赖逐字节核对后重试；详见最终状态，不把该失败尝试覆盖为成功。完整 native 门禁历史 rc1/copy-body timeout 未被 Coq 字段审计覆盖；本轮独立证明复检不称作完整门禁 rc0。

## 需要监督者：执行 GEMM 12h / 64 GiB 完整生成

遵守共同说明“预计超过 2 小时的完整运行”交接规则，以下长命令未由 worker 执行。三个 `runs/msg33-gemm-r58-v{128,256,512}-long-preflight01` 严格固定 SHA 预检均通过。命令数组另存 `runs/msg33-gemm-r58-handoff.json` 和包内 `proof/diagnostics/msg33/gemm-r58-handoff.json`。

从 work 先生成一次 lowering（输出目录须不存在）：

```sh
python3 pkg/proof/prepare_gemm_r58_original.py --run-dir runs/msg33-gemm-r58-supervisor-lowering01 --jobs 32
```

然后在三个独立终端运行：

```sh
python3 pkg/proof/prepare_rvv_units.py --run-dir runs/msg33-rvv128-r58-supervisor-long01-12h --vlen 128 --jobs 32 --lowering-dir runs/msg33-gemm-r58-supervisor-lowering01 --seconds 43200 --supervisor-long --memory-gib 64 --do-while-normalise --execute
```

```sh
python3 pkg/proof/prepare_rvv_units.py --run-dir runs/msg33-rvv256-r58-supervisor-long01-12h --vlen 256 --jobs 32 --lowering-dir runs/msg33-gemm-r58-supervisor-lowering01 --seconds 43200 --supervisor-long --memory-gib 64 --do-while-normalise --execute
```

```sh
python3 pkg/proof/prepare_rvv_units.py --run-dir runs/msg33-rvv512-r58-supervisor-long01-12h --vlen 512 --jobs 32 --lowering-dir runs/msg33-gemm-r58-supervisor-lowering01 --seconds 43200 --supervisor-long --memory-gib 64 --do-while-normalise --execute
```

完整包门禁也保留单独重放命令（其多个阶段可能合计超过 2 小时，仍预期报告 partial，不能视为已有整核证明）：

```sh
/usr/bin/timeout --kill-after=10 43200 python3 pkg/proof/check.py --jobs 32 --run-dir runs/msg33-supervisor-full-gate01
```

这里只交接运行，不申请新公理、输入域收窄或人工兼容补丁。若完整 GEMM R58 仍失败，再依据失败位置追加 after-k / 每输出行合并点；目前不声称这些额外切点已实现。

重试记录：搬移依赖第一次有 5 个 Coq 模块触及 240 秒外层时限；源码不变、仅提高外层预算至 1200 秒后均在约 18–22 秒通过。2597 个旧依赖源码在两次运行合计全部重编译；第二次复用第一次已编译的 2592 项，仅重编译该 5 项。第一版搬移控制器在依赖 rc1 后退出，尚未执行任何新 R58 字段证明，不能作为成功重放。资源规范化需在展开结构谓词之后再次执行；checked remember 同时泛化目标和假设中的向量值，保留更强 sequent。双向量/四向量入口复用既有 bias、cursor 和 panel bounds 引理，新事实均逐前提证明。初次观察器在读取写入中的 JSON 时退出，证明进程继续运行，后续改为原子状态写入/重试读取；初始 Z 赋值模式缺空格导致 Coq 解析失败，已修正；标量证明改用实际上界和稀疏算术上下文；零输入证明修正当前 zero 的捕获和每轮 fresh 引理名；资源剪枝试验在 300 秒内未完成，未计数；夹紧资源的初次 Prop 分解展开了语义谓词，已改为先匹配已证明事实；第一次封包比较路径误指旧 GEMM 根目录，随后改读实际 unit/unit.c。所有失败目录保留，最终归档只取独立审计通过的源码。

<!-- MSG33-END -->

<!-- MSG31-BEGIN -->
# MSG-31：R58 正对照通过；IGEMM 完整输出超时，交接长运行

**整核、caller、条件等价性仍未完成。** 已完整读取 MSG-31 和共同说明。R58 已用于三个 IGEMM RVV 单元；旧源码、公共合同、C-017b/C-018、官方 v1.6.6 intrinsic 库、原版 NaN 位反例及两个已签字补丁均未更改。监督者三个 GEMM 长任务目录未触碰。

## 结果与实际边界

四路整数复现全部经钉住的 rvv_ptr_lower **1.23.2** 加 `--do-while-normalise` 改写：原入口 Assert 成为 while(1) 头部 Inv。四路 QCP rc0；旧错误 entail_wit_2_split 消失，新回边显式存在量化状态。**36/36 实际字段**完成 Coq 证明、独立精确类型连接与 STANDARD 检查。源码在 `pkg/proof/diagnostics/msg31-r58-scope/`，重放 `pkg/proof/replay_r58_scope.py`；`runs/msg31-scope-package-replay01/status.json` 为 rc3。旧 do-loop 的四路复现和八个 Coq 否定证明保留；本轮不把超时称为 R58 绑定绕法无效。

三个完整 IGEMM 生成均在 **6900 秒 / 64 GiB** 上限返回 **QCP rc124**。日志已到 `End of function test_rvv` / `Start to print Coq files`，但完整 raw goal 未产生。因此 **R58 新字段分母未知，新增生产字段审计数为 0**；证明控制器未启动任何字段证明（`runs/msg31-proof-controller01/status.json`）。未归档不完整目标，也未继承旧通过计数。

| VLEN | wall 秒 | QCP rc | 峰值 RSS KiB | 完整 raw goal |
| --- | ---: | ---: | ---: | --- |
| 128 | 6907.7 | 124 | 46038532 | 未产生 |
| 256 | 6908.1 | 124 | 45839584 | 未产生 |
| 512 | 6908.7 | 124 | 45663924 | 未产生 |

完整命令、stdout/stderr 及残留临时文件均留在 `runs/msg31-igemm-rvv{128,256,512}-r58-full01/`；全部大小/SHA、CPU/RSS、终态在 `runs/msg31-r58-native-summary.json`，精简副本在包内 `proof/diagnostics/igemm-r58-native-timeout.json`。局部 SUCCESS 不计为生成完成或整核通过。

旧 corrected02 仍为 **852/891、853/891、853/891**，只适用于旧 do-loop 目标。MSG26 原始一代另存；未混合代际。主 native full gate 的既有 copy-body timeout / rc1 结论没有被本轮 Coq 正对照替换。

## 包内更改与复用

新增独立 `tools/rvv_ptr_lower-v1.23.2/`，工具 SHA 为 `2dd02a1220e74add4c3f8bb05ca6164957f274d06ffed6383a5223e3738ffb24`；legacy 工具保留。ledger 的 `igemm_r58_lowering` 钉住版本、文件、显式开关、lowered SHA 和生成目标文件。`proof/prepare_igemm_r58_original.py` 仅 lower 冻结 Bopt IGEMM；原注释生成器添加可选开关。三个候选 C 冻结在 `proof/candidates/igemm-r58/vlen{128,256,512}.c`，期望 SHA 在 `proof/r58-generation-targets.json`；新命令先核验全部外部工具 SHA、原始源码 SHA、lowered SHA、最终 unit SHA。

新工具关闭开关时 C tokens 等于旧 lowering；原注释器默认生成的 128 位 unit 与冻结 corrected02 **逐字节相同**（`runs/msg31-legacy-compatibility.json`）。R58 仅九个规则编辑，覆盖三个 do-loop；三份公共合同与旧版本逐字相同（`runs/msg31-r58-input-comparison.json`）。入口不变式包含原 Assert 的 p>0，回边非零才能重入；未新增公共输入条件。所有 C/头/补丁仅英文。

复用全部 39 模型、官方库、既有策略及约九成原注释前端逻辑；新写工作集中在 R58 接线、整数正对照证明、固定 SHA 和运行交接，未重新设计 kernel 数学模型。预备的实际字段重接脚本仅留在 `dev/msg31/`，因无完整 raw 而未执行；包内没有缺 manifest 的新证明入口。

## 搬移与验证

`runs/msg31-portable01/status.json`（rc3）记录仅复制 pkg 到 `/tmp/c03-msg31-portable01/pkg` 后，新建 39 模型及审计、四路 QCP/36 字段/独立 STANDARD、R58 lowering 和三种 VLEN prepare-only，全部通过。三个 unit SHA 与实际超时输入一致；prepare-only 不声称执行了完整 QCP。后续补强的固定 SHA 检查已由 `runs/msg31-r58-lowering02-pinned`、`runs/msg31-r58-pinned-prepare{128,256,512}-02` 通过。最终包的补充搬移复检及完整性结果另见 MSG31 final 文件。

重试记录：首次小复现驱动误取了前缀内另一个函数的 With 注释而报 undeclared avl，已在独立 02 目录取正确函数合同修正。初始 Coq 脚本的帧替换及返回等式未闭合，最终归档版本均已证明并独立重放。自动见证诊断单独留在 work，不计生产字段。

## 需要监督者：12 小时 / 64 GiB 完整生成

共同说明要求“预计超过 2 小时的完整运行”交给监督者；本 worker 未启动以下长命令。三个严格 prepare-only 长预算预检 `runs/msg31-rvv{128,256,512}-r58-supervisor-preflight01` 均通过，期望 unit SHA 一致，QCP 未执行，命令已含 43200 秒和 64 GiB。完整命令数组及目标 SHA 见 `runs/msg31-long-handoff.json`。

从 work 先运行一次（目录须为空/不存在）：

```sh
python3 pkg/proof/prepare_igemm_r58_original.py --run-dir runs/msg31-r58-supervisor-lowering01 --jobs 32
```

然后可在三个独立终端运行：

```sh
python3 pkg/proof/prepare_igemm_rvv_units.py --lowering-dir runs/msg31-r58-supervisor-lowering01 --run-dir runs/msg31-igemm-rvv128-r58-supervisor-long01-12h --vlen 128 --jobs 32 --do-while-normalise --memory-gib 64 --seconds 43200 --supervisor-long --execute
```

```sh
python3 pkg/proof/prepare_igemm_rvv_units.py --lowering-dir runs/msg31-r58-supervisor-lowering01 --run-dir runs/msg31-igemm-rvv256-r58-supervisor-long01-12h --vlen 256 --jobs 32 --do-while-normalise --memory-gib 64 --seconds 43200 --supervisor-long --execute
```

```sh
python3 pkg/proof/prepare_igemm_rvv_units.py --lowering-dir runs/msg31-r58-supervisor-lowering01 --run-dir runs/msg31-igemm-rvv512-r58-supervisor-long01-12h --vlen 512 --jobs 32 --do-while-normalise --memory-gib 64 --seconds 43200 --supervisor-long --execute
```

这些新目录均不同于监督者现有 GEMM 长任务。长运行完成后须先检查 QCP rc0、完整 goal 和固定 unit SHA，再连接实际字段并独立 STANDARD；当前不能确认生产回边的新公式。原 do-loop 缺陷证据继续保留，本轮无新公理或 spec 收窄裁定请求。

最终复检：`runs/msg31-final-status.json` 保持 rc1/partial/formal_complete=false，长运行交接已就绪。`runs/msg31-final-integrity.json` 校验 7569 个包文件、101 个 Python AST、103 个 C/头/补丁英文检查，旧包既有文件仅 README 和注释生成器变化。7411 个数学/正对照输入与首次搬移副本逐字节一致。最终 `/tmp/c03-msg31-final-core03/pkg` 再次原生生成四路正对照、证明并独立 STANDARD 查询 36 个字段，并通过 lowering 与三种 VLEN 的 12h/64GiB prepare-only；模型复用首次搬移时全新构建且源 SHA 不变的 39 模型，不声称又重建模型。额外搬移重放 `/tmp/c03-msg31-proof-portable02/legacy-replay` 的旧 corrected02 源码 **2597/2597** 编译通过（无失败/待定），仅作旧依赖复检，不增加新生产字段，也不替代主 native 门禁。

<!-- MSG31-END -->

<!-- MSG30-BEGIN -->
# MSG-30：实际字段推进、GEMM 交接与 QCP 重入阻塞

**整核、caller 和条件等价性证明仍未完成。** 已完整读取 MSG-30、BRIEF、共同说明、REPORT 与 MSG-27/29b，复用旧证据，没有重跑已通过的 GEMM 切片或修改 kernel C、公共输入域、intrinsic 合同及公理。原版 NaN 位反例、C-017b/C-018、两个已签字兼容补丁、v1.21 lowering 和 v1.6.6 官方库保持原样。

## IGEMM 实际目标（逐字段类型连接及独立 STANDARD）

| VLEN | MSG26 原始版本 | corrected02 当前 | 当前待证 |
| --- | --- | --- | --- |
| 128 | 529/891 | **852/891** | 39 |
| 256 | 528/891 | **853/891** | 38 |
| 512 | 528/891 | **853/891** | 38 |

当前三个完整 raw goal 的 891 个 Module Type 字段集合、unit/goal SHA 均未更改。相对于 MSG29b，本轮新增 931 个不同实际字段；没有把旧 MSG26 通过状态拼接到新公式。全部剩余纯字段已闭合；窗口打开/恢复、输出进度、bias/权重边界及大量资源帧已关闭。证明常量、实际公式、来源与审计 SHA、全部待证名称：`runs/msg30-corrected-closure.json`。精确 Coq 行/定义 SHA/模型依赖：`runs/msg30-pending-packet01.json`。

新增证明已归档 corrected02，当前为 2597 个源码模块、2558 个实际字段；来源包不含 .vo。主要复用已有打包、展开边界、窗口、钳位和进度引理；新写 WeightBounds、DepthBounds、SelectedAddress 三个小支持文件。9 个较大纯字段由显式深度界替代通用 nia 后，在同一 120 秒外层预算内通过。所有 Coq 命令均有外层有限 timeout、内存不超过 32 GiB、jobs32，无战术级 timeout。

少量作用域结束的结构资源字段仍在外层 120 秒超时；逐阶段诊断定位到通用数组遗忘/堆帧处理。三种局部匹配策略的诊断均保留，未计入通过数，也未纳入包。不能把超时当作假命题或 kernel 反例。

## 需要监督者：QCP do-loop 入口 Assert 重入绑定

完整说明在 `REQUEST-QCP.md`。当前实际 entail_7_1/2、16_1/2、23_1/2 存在当前向量数组与较早自由 ghost 向量之间的绑定缺口。开发版仅将三个入口 Assert 的 ghost 名逐点唯一化；完整真实 32 列 do-loop（两类输入分支、两种深度循环和回边）在 `runs/msg30-igemm-fresh-merge-do01` 以 QCP rc0、901.724 秒、64 GiB 生成，313 个切片字段没有计入整核。实际 do_probe_entail_6_1/2 仍要求较早 Merge0V0..3，缺少新的 EX；改名没有解决问题，生产目标未替换。

四份 C tokens 相同的整数诊断均 QCP rc0，包含显式计数快照和独立 ghost 命名对照。其八个实际导出 split 义务的否定已由 Coq 编译，独立查询全部 Closed under the global context（`runs/msg30-scope-counterexample01`）。N=2、旧计数=2、旧值=0、新值=1、当前计数=1 满足纯前提，却使生成结论 0=1/1=0 不成立。这是生成义务的反模型，不是 kernel C 行为的反例；也不表示 31 个待证 entail 全部已被逐个判假。

复现已纳入 `pkg/proof/diagnostics/msg30-merge-scope/`，独立入口 `pkg/proof/replay_merge_scope.py --jobs 32 --models-dir MODEL_RUN --run-dir EMPTY_RUN --regenerate` 会核对工具/源码 pins，重新生成原查询，再编译八个否定及独立类型/假设查询；通过仍为 partial rc3、正向 kernel 字段贡献为零。按共同说明的工具缺项规则交监督者处理，请提供受检查的注释绕法或 QCP 修复；不加新公理、不固定输入、不改 kernel C 来绕过。

## GEMM 汇合：复用已完成结果并重新严格准备

MSG29b 已完成生产注释、24 点全部活跃局部/向量/只读帧的清单、入口适配器和实际切片新增 Assert 的 Coq/独立 STANDARD 检查。MSG29c 搬移尾项也已终态通过，恢复记录为 `runs/msg30-recovery01`。本轮未重复这些已通过的证明或切片。相同完整 case3 切片、1800 秒/64 GiB 的既有对照：

| 切片 | QCP | 墙钟秒 | 峰值 RSS KiB |
| --- | --- | --- | --- |
| 基线 | 124 | 1802.356 | 16933248 |
| 完整 Inv 汇合 Assert | 0 | 656.624 | 12191336 |

峰值 RSS 降低约 28%；这是切片观测，不外推整核完成时间。源文件只相差一个 Assert，C tokens、原 Inv、前后条件相同。完整证据 `runs/msg29b-gemm-comparison.json`；本轮机器交接 `runs/msg30-gemm-handoff.json` 核对当前单元 SHA、活跃帧清单和三路 fresh strict lowering/prepare-only。

以下三条超过两小时，只交监督者执行，本 worker 未启动；run-dir 当前均不存在：

```sh
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-128 --run-dir runs/msg30-rvv128-merge-supervisor-long01-12h --seconds 43200 --memory-gib 64 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-256 --run-dir runs/msg30-rvv256-merge-supervisor-long01-12h --seconds 43200 --memory-gib 64 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-512 --run-dir runs/msg30-rvv512-merge-supervisor-long01-12h --seconds 43200 --memory-gib 64 --execute
```

## 搬移与门禁边界

仅复制 pkg 后的 fresh 搬移检查已终态通过：39 个模型模块、2597/2597 个证明源码模块全部重编译（1366.121 秒）、0 失败；独立 STANDARD 审计 2558 个实际字段和另列 71 个支持查询，共 2629 查询全部通过（79.857 秒），三路计数再次确认为 852/891、853/891、853/891。控制记录 `runs/msg30-portable-proof01` 为 partial rc3，未声称整核闭合。

最终 7540 pins 包又只复制到 `/tmp/c03-msg30-scope-relocation01/pkg`，工具复现入口在该目录重新执行四路 QCP，生成目标与冻结 raw 字节相同，八个 Coq 否定及独立假设查询再次通过，仍为 partial rc3。`runs/msg30-final-portable-input-comparison.json` 核对正向搬移快照的 7520 个文件与最终包完全相同；既有文件仅 README 改动，另新增诊断工件，所有正向模型/合同/C/目标/证明源码都相同。

最终文件清单、Python AST、93 份 C/头/patch 英文检查、官方库 285 个文件和所有外部工具 SHA 全部通过（`runs/msg30-final-integrity02.json`）。旧包文件只有 README 和 corrected02 manifest 改动，原 C 与公共合同逐字未变。机器终态 `runs/msg30-final-status.json`。这些独立 Coq 结果不覆盖原 native full gate 的 rc1：MSG29b portable04 仍因 copy-body 原生运行超时而未通过。

本轮全部开发、失败、重试、诊断和成功记录均保留在 runs/msg30-* 与 dev/msg30/。可观测资源和命令保留于 status/time 日志；token/API 金额不可观测，记未知。未做无复用工时对照，不虚构节省小时数。

<!-- MSG30-END -->

<!-- MSG29C-BEGIN -->
# MSG-29c：API 中断后继续

已完整读取 MSG-29c 及共同要求。旧工具会话无法恢复；修正版搬移源码重放最后状态为 2026-11-16 20:20:57 UTC：1362/1663 个模块已记录 coqc rc0、0 失败、270 待调度及 31 活跃，没有最终 replay_passed，不能推断 native 退出码或语义失败。完整状态快照、全部已完成源码和 .vo SHA 在 `runs/msg29c-resume-snapshot01/`。

已核对当前包与 portable04 复制包全部 6587 pins、ledger 及外部工具 SHA 均不变（`runs/msg29c-input-pins.json`）。因此只在同一个精确候选、同一个源码/模型目录续跑：复用 1362 个有 rc0 记录且源码 hash/.vo 齐全的模块，重新编译其余 301 个，包括中断时所有未记录成功的活跃任务；不接受它们遗留的 .vo 作为通过证据。续跑程序复用包内 runner，保持 jobs32、Coq 每进程 32 GiB、有限外层 timeout；代码与独立审计规则不变。续跑为 `dev/msg29c/resume_replay.py`，记录在 portable04/corrected-replay 的 resume_history。

上一轮已完成 A 侧 966 模块搬移重放、506 个实际字段的独立 STANDARD 审计；GEMM 汇合已集成、实际切片新增 Assert 已证、时间/RSS 对照及三条 12 h/64 GiB 新命令均在下方 MSG29b。当前已独立检查的修正版字段仍为 543/891、542/891、542/891；完整函数和 caller 未关闭。完整门禁 portable04 仍为 rc1（copy-body 原生运行 300 s 超时未决），不会由独立 Coq 结果覆盖。

续跑已完成：1663/1663 个模块全部通过、0 失败，补编译 301 个模块用时约 100 秒，所有原/新 coqc 命令均保留在同一目录的 status.json，resume_history 记录了快照来源。修正版独立搬移审计已通过：`/tmp/c03-msg29b-portable04/corrected-audit/status.json` 核对 1627 个实际字段和另列 67 个支持查询，共 1694 查询、0 失败；三路计数确认为 543/891、542/891、542/891。GEMM 局部包继续重放/审计，控制记录为 `runs/msg29c-portable-proof-tail01`；每个完成项继续更新本节。

<!-- MSG29C-END -->

<!-- MSG29B-BEGIN -->
# MSG-29b：GEMM 汇合已交接，IGEMM 实际 VC 继续推进

已完整读取 MSG-29b 及共同要求。整核、caller 和等价性闭合均未完成，所有交付状态保持 partial、formal_complete=false。原版 NaN 位反例仍为主结论，C-017b/C-018、冻结 A/Bopt、两个已签字兼容补丁、v1.21 lowering 与官方 v1.6.6 合同库均保留。未新增公理、intrinsic 合同或公共输入限制。

## IGEMM：原始与修正版分别核验

| VLEN | MSG26 原始目标已证/总数 | 当前修正版已证/总数 | 修正版待证 | 修正版 QCP |
| --- | --- | --- | --- | --- |
| 128 | 529 / 891 | 543 / 891 | 348 | rc0，2244.121s |
| 256 | 528 / 891 | 542 / 891 | 349 | rc0，2228.033s |
| 512 | 528 / 891 | 542 / 891 | 349 | rc0，2234.174s |

计数来自完整原生 raw goal 的 891 个实际 Module Type 字段；三路修正版公式/SHA 各自冻结，字段集合与原目标相同，但没有复用原版通过状态。`runs/msg29b-igemm-corrected-replay01` 已将既有 1620 模块针对新公式从源码全部重编译，`runs/msg29b-igemm-corrected-audit01` 的 1585 个实际字段与另列 65 个支持查询全部独立 STANDARD 通过。另增 21 个载入边界字段和 21 个资源字段，均已独立类型/白名单审计；资源证明显式清除 `_pure` 蕴含前提，证明更强的义务。

修正版精确字段、证明常量、源文件与审计 SHA、全部待证名称：`runs/msg29b-corrected-closure.json`。原始 MSG26 对应 `runs/msg27-raw26-closure.json`。所有三路完整 Goal 模块仅补入由本路冻结 typedef 导出的 Layouts import，没有删减原公式。

修正版保留四项纯注释修正：字节组差显式用 Coq Z.sub；内层保留已知 nc>=32/16；输出进度保留 0<=vl；四标量窗口保留从完整数组所有权导出的长度。公共合同和 C tokens 逐字不变，完整对照 `runs/msg27-annotation-audit.json`、`runs/msg27-annotation-candidate.patch`。原四标量调用片段的 11/11 字段、完整实例和独立审计已闭合（`runs/msg27-four-complete01`），不代替整循环/函数/caller。

API 容量中断后的旧三路 MSG27 生成和源码重放均无原生终态，四个工具会话不可恢复；最后日志时间为 17:28 UTC 左右。没有推断其 native 退出码或语义失败。`runs/msg29b-recovery-status.json` 保留证据；本轮在新目录重新执行每路 7000 秒/64 GiB 有限生成，均已实际 rc0。

## GEMM：完整活跃帧与精确值汇合

生产生成器在每路 8 个原深度 unroll-loop 体入口插入“原完整 Inv + 已知 k>=16”的 Assert；全部 24 个原 Inv 另保留 min/max 的 bits32 等式，避免数值浮点相等丢失正负零等存储位联系。没有改普通 C tokens 或公共 With/Require/Ensure。每个汇合点的全部活跃标量、指针、向量值、只读资源和 out_state 均被保留，`pkg/proof/gemm-merge-live-inventory.json` 给出逐点清单及单元 SHA。三路 fresh strict lowering/prepare 与 supervisor prepare-only 均通过。

24 个汇合入口适配器（3 VLEN × 4 行数 × main/tail）各自 2/2 实际字段、完整 VC_Correct 实例和独立 STANDARD 均通过。原始两次 clamp 参数载入的 4/4 字段及完整实例也已检查，从原存储推导 exact-bits 联系，不增加浮点限制。按值向量参数的根单元在适配器断言中全部保留，没有作为垃圾丢弃。

更进一步，完整原 case3 unroll-loop 切片的 213 个 raw 字段全部保留并完成 Goal 模块编译；新增 Assert 的实际字段在 `runs/msg29b-gemm-full-cut-coq02` 闭合并经 `runs/msg29b-gemm-full-cut-audit01` 独立 STANDARD 审计。其余 212 个切片字段仍待证，不能据此宣称完整循环或 kernel 已证明。

| 相同完整 case3 切片（64 GiB / 1800 s） | QCP | 墙钟秒 | 峰值 RSS KiB |
| --- | --- | --- | --- |
| 基线 | 124 | 1802.356 | 16933248 |
| 汇合 Assert | 0 | 656.624 | 12191336 |

只删除新增单个 Assert 后，两份探针源文件逐字相同；所有 C tokens、原 Inv 和前后条件一致。该切片观测到峰值 RSS 降低约 28%，生成预算比 >2.74；不外推整核完成时间。原生 argv、time-v、源 SHA 及控制比较见 `runs/msg29b-gemm-comparison.json`。监督者报告旧 12 h 三路约 17800–17970 s、rc139 并触及 64 GiB 地址空间限制；旧目录和进程记录未改动，也不提高上限。

## 需要监督者：三路 GEMM 完整生成

以下超过两小时的命令只交监督者执行，本 worker 未启动；新 run-dir 必须不存在。三路相同参数的 prepare-only 核验及单元 SHA 已记录于 `runs/msg29b-gemm-handoff-status.json`。

```sh
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-128 --run-dir runs/msg29b-rvv128-merge-supervisor-long01-12h --seconds 43200 --memory-gib 64 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-256 --run-dir runs/msg29b-rvv256-merge-supervisor-long01-12h --seconds 43200 --memory-gib 64 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-512 --run-dir runs/msg29b-rvv512-merge-supervisor-long01-12h --seconds 43200 --memory-gib 64 --execute
```

| VLEN | 新 GEMM unit SHA256 |
| --- | --- |
| 128 | `6dbce787734dd34a61c8c487d31c6c8a2ee9957f6ac90f7a0715a57ca1bddd40` |
| 256 | `7a9c584f07191617cc27f2db5f5b27991c1d545efc82a7e613dc8428a94a17a6` |
| 512 | `faa5eade192201baa039b10050d297d36c9545456dac0f80d7837494220aa7e6` |

## 搬移、完整门禁与 A 侧证明重放修复

仅复制 pkg 的第一份新完整门禁 `/tmp/c03-msg29b-portable01/full-gate` 最终 rc1：模型、lowering、原版反例、条件差分、support、44 个 copy-body 配置及 NEON 788 个当前字段审计均通过；A 侧 IGEMM 重放 959 模块通过，6 模块在外层 240 秒超时。这次失败不是旧 QEMU 问题，也不是 kernel 语义反例。

六字段为 C03CurrentProof.partial_solve 68/69 与 C03CurrentResources.partial_solve 62/63/70/71。只将其通用寄存器地址重写换成已经检查的局部地址等式，六个原目标陈述逐字不变，现均在原 240 秒限制内通过（145–180 s）；六字段和引理独立 STANDARD 通过，证据 `runs/msg29b-neon-address-repair01`、`runs/msg29b-neon-address-repair-audit01`。这项源证明修复已纳入包，不增加原 A 侧 788/883、506/642 的计数。

第二份仅复制 pkg 的目录 `/tmp/c03-msg29b-portable02` 已完成 39 个模型/策略/假设检查，历史原始 IGEMM 的 1620 模块、1585 实际字段和 65 个支持查询，以及 GEMM 的 106 模块、53 个局部/切片字段和 52 个完整实例支持查询，均 fresh 源码重放及独立 STANDARD 通过。

最新完整搬移门禁 `/tmp/c03-msg29b-portable04/full-gate` 已终态 rc=1，diagnostics_passed=False，formal_complete=False；详见该目录 status.json。

第三份完整门禁 portable03 的原版/条件组件在并发阶段遇到 90 秒 QEMU 超时，rc1。两个代表性精确重放在相同 90 秒预算下以 7.6/8.5 秒通过，所有失败的条件命令亦已原样独立重放；对应成功/失败版本的代码段、只读段和输入逐字相同。此证据支持资源/运行时干扰的诊断，不是 kernel 反例或原失败门禁的通过。保留 `runs/msg29b-native-timeout-replay01`、`runs/msg29b-native-timeout-all-replay01`。门禁现将 native 各组件与 Coq 池分阶段调度，所有检查、输入、编译前提、每组件 jobs32 和原超时均不变，不加入重试或跳过。

当前包 6587 个 pins 已封存，官方库/工具 SHA、Python AST 和 87 份 C/头/patch 禁中文检查通过。新增源包为 historical raw26（1620 模块）、corrected02（1663 模块）和 GEMM merge29b（106 模块）；源码包不含 .vo。所有新改主 QCP runner 强制 64 GiB，Coq 有有限外层 timeout、每进程不超过 32 GiB、jobs32，无战术级 timeout。新候选所有完整函数和 public caller 仍未关闭；完整门禁至多能取得 partial rc3，绝不会据局部查询改成 rc0。

portable04 的分阶段门禁仍为 rc1：模型、原版反例（70.618 s）、条件差分全部 44 配置（72.607 s）及数值 support 均通过，copy-body 多个两架构配置触及原有 300 s 限制，未进入后续 Coq 阶段。不将超时当数值反例，不以旧成功或额外重放覆盖本轮失败，也不再扩大预算。`runs/msg29b-native-copy-timeout-packet.json` 保存原/新生成头 SHA（均相同）、二进制段比较及全部原命令；仅分析固定有界 copy fixture 的源码范围，未增加运行用例。原生运行稳定性需要监督者在主机环境复核。

独立于失败的原生门禁，已从 portable04 复制包完成 A 侧 IGEMM 全部 966 模块 fresh 源码重放和 506 个当前字段的独立 STANDARD 审计。修正版 RVV 与 GEMM 局部包由 `runs/msg29b-portable-proof-tail01` 继续顺序重放/审计；独立 Coq 成功不会将完整门禁 rc1 改成成功。

修正版剩余义务的精确 Coq 定义行、定义 SHA 与依赖分类：`runs/msg29b-corrected-pending-packet.json`。每路尚有 188 个纯字段、31 个 entail、9 个 which，以及 120/121 个资源字段；没有伪造 C 源行映射。

<!-- MSG29B-END -->
<!-- MSG27-BEGIN -->
# MSG-27 进展（整核证明尚未完成）

以下计数仅对应监督者完成生成的 MSG26 原始完整 raw goal，均已逐字段 Coq 编译、类型连接和独立 STANDARD 审计。修订注释后的新目标另外记录，未拼接候选间的通过状态。

| VLEN | MSG26 已证 / 总数 | 仍待证明 | 修正版生成 |
| --- | --- | --- | --- |
| 128 | 529 / 891 | 362 | QCP rc=0, 2244.121s；Coq 尚未连接 |
| 256 | 528 / 891 | 363 | QCP rc=0, 2228.033s；Coq 尚未连接 |
| 512 | 528 / 891 | 363 | QCP rc=0, 2234.174s；Coq 尚未连接 |

精确字段、证明常量、源码 SHA、独立审计及全部待证名称：`runs/msg27-raw26-closure.json`。原始目标每路均为 891 字段，不以日志事件估计分母。

实际公式检查发现四项注释信息需要修正，现已集成生成器：载入组索引用显式 Coq `Z.sub` 表达字节地址差；内层 Inv 保留所在分支的 `nc>=32/16`；输出进度保留 `0<=vl`；四标量窗口拆分/恢复保留由完整数组所有权蕴含的长度。普通 C tokens 和公共 Require/Ensure 不变，没有新增输入条件、C 修改或公理。

四标量原始读取片段 `runs/msg27-four-caller-probe01` 的入口不假设新增的长度事实；`runs/msg27-four-complete01` 已关闭实际 11/11 字段、完整 VC_Correct 实例及独立 STANDARD 审计，包含从数组所有权导出长度的入口义务。这是局部片段结果，不能代替整循环、原函数或 caller。

Coq 资源证明另修复了通用寄存器地址归一化的性能问题：`runs/msg27-aux-profile01` 在该步骤 90 秒超时；已有 STANDARD 公理的局部地址等式 `dev/msg27/AddressEq.v` 编译并独立审计通过，同一个实际字段在 `runs/msg27-wrapper-address01` 以 11.474 秒闭合，仍显式丢弃 `_pure` 蕴含前提。没有使用禁用的 `addr_of_arrow_field_inv`。

显式减法的完整首个 do 循环对照 `runs/msg27-explicit-sub-do01` QCP rc=0，1716.359 秒；canonical 坐标开发对照 `runs/msg27-canonical-do01` 为 rc=0，1632.119 秒。它们仅为开发诊断，未计入整核字段。第一版三路候选 `msg27-igemm-rvv{VLEN}-candidate01` 因随后发现四标量长度事实遗漏而主动撤回：工具会话返回 130，native qcp_rc 未单独观测；各目录已保存 administrative-stop 与终态记录。不是 kernel 语义反例。

修正版生成命令（本 worker 已执行，每条 7000 秒有限预算、小于两小时、64 GiB）：

`python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-128 --run-dir runs/msg29b-igemm-rvv128-corrected-full01 --seconds 7000 --memory-gib 64 --execute`
`python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-256 --run-dir runs/msg29b-igemm-rvv256-corrected-full01 --seconds 7000 --memory-gib 64 --execute`
`python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-512 --run-dir runs/msg29b-igemm-rvv512-corrected-full01 --seconds 7000 --memory-gib 64 --execute`

三路新鲜 strict lowering 和准备均通过，见 `runs/msg27-package-lowering01`、`runs/msg27-package-rvv{VLEN}-preflight02`。只有 IGEMM 的目标 SHA 和注释生成器更新；未干预 GEMM 监督者长跑。

- RVV128 当前 unit SHA：`29642a0f2ec2b335c0be2f8cccdb2cc2c3fa55670ce2f07cb7a6bb4165a905e4`。
- RVV256 当前 unit SHA：`39544e8d4f854065697adf769b0ab819c1d882a4aa9f7980c70f5f9f28b0d30c`。
- RVV512 当前 unit SHA：`f86766eb60fe8f550bad6194b607add5ab2899208868cf87dc729fea951aba6d`。

原版 NaN 不等价主结论、C-017b/C-018、已签字兼容补丁及冻结源码保留。原完整总门禁 `runs/msg20-check04` 的 rc=1 未覆盖，尚未通过完整搬移门禁；所有整核/等价性 `formal_complete` 保持 false。

<!-- MSG27-END -->
# c03：MSG-26 IGEMM 入口汇合修复及 GEMM 六小时诊断

已完整读取 MSG-26-c03.md 与公共约束，亲读两组三路实际终态。IGEMM并非缺少下一块资源：原生错误是32列路径内层入口Inv的纯上下文不兼容，完整input window、out_state、vmax/vmin/vacc0..3都在。每个entry do-loop开头加入“原完整Inv + 已知p>0”的Assert后，受控完整32列do-loop由旧版1052.926秒rc1变为新版1077.327秒rc0；C与前后条件完全相同，覆盖zero/nonzero、两种深度循环和重入。生产unit仅新增3个Assert，其余字节保持不变。

GEMM六小时运行均在case3主块四次展开的最后几次FMA/copy终止，原源码2222–2226行附近。最大单状态含784个EX变量、2888条纯条件和296个空间项。新鲜同循环切片的对照：基线1800秒超时，body-entry Assert版790.297秒生成完成，RSS由15.55百万KiB降至11.73百万KiB。该原型只留在work；新增Assert的实际Coq字段仍有探针参数根单元的帧义务，未闭合，未替换正在运行的原GEMM十二小时目标。

新的三条IGEMM长命令见文末MSG-26段。三路严格准备及pkg-only搬移准备通过。整核仍formal_complete=false、partial rc3，全部新切片字段仍待证明；原A侧字段统计未增加，旧总门禁rc1未覆盖。没有重复MSG-23/24/25已经通过的微探测。

# c03：MSG-25 IGEMM 标量注释修复与交接

已完整读取 MSG-25-c03.md 和 E1-COMMON.zh-CN.md，并亲读三路 IGEMM 新长跑的实际失败窗口及 stderr。资源仍在：现有 `store(pointer_offset(a0,0),...)` 与 `*a0` 所需的 `store(a0,...)` 不匹配。仅将直接解引用对应的借用地址保留为 a0；三路每路各6处注释变化。所有 C tokens、入口/intrinsic 合同、循环 Inv 与输入域逐字不变，GEMM 目标和正在运行的监督者目录未改动。

三种 VLEN 的旧/新标量对照分别 rc1/rc0。三路32列路径的整个原始余项循环均 QCP rc0，最长160.695秒；128位另外两条路径的整个余项循环也通过，均低于1800秒。实际标量片段7个Coq字段及完整VC_Correct实例已编译、独立STANDARD审计通过，三路对应raw goal逐字相同。完整循环的生成字段、原始入口到Inv与caller仍待关闭，整核未完成。

本轮新的三条 IGEMM 长命令见文末 MSG-25 段。GEMM 继续使用 MSG-24 的既有运行；本轮只替换 IGEMM 交接目标。部分状态rc=3、formal_complete=false，旧总门禁rc=1未覆盖。

# c03：MSG-24 输出写回注释修复与交接

已亲读三路新长跑的实际终态。SEP 有 `FloatArray.full(c0,vl,...)`；失败来自该地址与展开地址的匹配，并非输出资源不存在。现以存在地址见证匹配真实写回，再将地址差为零保留为证明义务；同时修复后续局部变量资源保持和尾循环析取分支问题。只改注释生成器，所有 C tokens、入口 Require/Ensure、intrinsic 声明和输入域不变。

最终 GEMM128 的 case4 主块写回及 nc/指针更新探测 rc=0，150.672 秒。四种行数的尾部切点探测均已到达函数后置条件，最慢 852.031 秒；最终候选与这些尾部探测源码逐字相同。IGEMM 三个写回段也均 rc=0。这里只确认局部符号执行/VC 生成；这些切片的 Coq 字段、原函数入口到切点、完整回边和 caller 尚未闭合。三个通用注释引理已 Coq 编译并通过独立 STANDARD 审计。

新的六路长命令见文末 MSG-24 段；六路包内准备与仅复制 pkg 的两个准备检查均通过。整核 formal_complete=false、部分结果 rc=3，旧总门禁 rc=1 未覆盖。MSG-23 的命令与哈希保留为历史，交接改用 MSG-24 命令。

# c03：MSG-23 注释修复与长跑交接

已完整读取MSG-23-c03.md及E1-COMMON.zh-CN.md。三路RVV GEMM的原始stdout/stderr均已核对：问题不是A行资源消失，而是原始地址与pointer_offset(p,0)的资源查找不匹配，出现在case4、16列主块、vl=8的k余项路径。

只修复rvv_borrow.py的寻址形式保留：*akN对应store(akN)，akN[j]仍对应store(akN+j)。三路每路仅40处注释地址变化，C tokens、公共与intrinsic合同、循环Inv和输入域均未变。控制探测旧版QCP rc=1（0.279秒）、新版rc=0（0.597秒）；实际四行标量片段13个VC及完整VC实例全部Coq通过，独立STANDARD审计通过。整循环1800秒探测已在647.885秒完成QCP生成，rc=0；这不是循环Coq证明或整核完成。

六个包内目标准备均通过；复制pkg到/tmp后的GEMM128与IGEMM128准备哈希相同。下面列出新的六路监督者长命令。全核仍未完成；此前A侧788/883与506/642字段结果不因这次局部修复增加。上轮总门禁check04的QEMU执行异常仍保留，不宣称最新全门禁成功。

# c03：MSG-20 当前状态（历史记录见下文）

原版 NaN 位差异反例保留。C-017b 下的完整等价证明尚未完成。最新总入口 `runs/msg20-check04` 返回 **rc=1**：旧QEMU的copy-helper普通差分出现信号终态；diagnostics_passed=false。当前A侧源码重放及独立假设审计均已通过（部分结果rc=3），不能把它们冒称整核成功。当前统一库为 v1.6.6，规则工具 v1.21.0；未修改 kernel C 或公共输入域，只有既有两个签字兼容补丁。

两份 A 侧完整功能目标已生成：IGEMM `runs/msg20-igemm-functional02`（QCP rc=0，3272.123秒，642字段，unit d97d8e86…），GEMM `runs/msg20-gemm-functional01`（rc=0，2918.705秒，883字段，unit ca3a61a6…）。生成成功不代表 Coq 证明完成。

旧 IGEMM 447 个字段已在 `runs/msg20-igemm-replay03` 从457份源码重编译，0失败；`runs/msg20-igemm-audit03` 对447字段独立STANDARD审计全过。它们基于旧641字段目标，不能直接计入当前642字段。新目标先由 `runs/msg20-igemm-actual01` 完成213次 Coq 类型转换检查，再逐项重证及修复，总计506/642字段已归档；GEMM为788/883。两份实际目标的待证字段分别136、95，完整名称见包内current_pending。

`runs/msg20-check01` 的完整诊断门禁 rc=3，diagnostics_passed=true，1153.914秒。它审计的是当时冻结的441字段包；精确快照保存在 `runs/msg20-check01/package-snapshot/`（全部1809 pins已核验），不代表后续更新包已通过该门禁。

# c03：MSG-17a 注释候选与重新钉住版本

已完整读取 MSG-17a-c03.md 和 E1-COMMON.zh-CN.md。
**原版不等价及旧C-017不足的反例继续保留；当前条件目标为C-017b。实际整核证明未完成，不能登记正式rc=0。**
没有修改冻结原版或kernel C，没有改变Require/Ensure，没有新公理或语义修复变体。
本轮找到已知QCP-006小复现的注释绕法，并把它作为实际IGEMM候选；实际完整运行尚未完成，候选有效性仍待长跑确认。

## 原生回溯的静态分析

监督者 runs/msg13-supervisor-gdb01 捕获SIGSEGV。Linux二进制已剥离符号，nm/addr2line不能直接给出函数名。
但同一发行包的mac-x86-64二进制保留6010条符号：Linux函数入口0x1167520的前30字节在Mac二进制中唯一匹配`_ExprExec`。
该匹配函数中三个相同偏移的直接调用依次落在`AsrtListExprExecRightValue`、`WitnessTrySolve`、`WitnessMerge`；
邻近调用片段对应`SymbolicExec`，上层两帧对应`yypush_parse`与`parse_program`。
这是跨平台二进制匹配的推断，不是假称Linux存在源码调试符号。指纹、两个二进制SHA与调用目标见 runs/msg17-symbol-analysis/。

故障指令0x116753a是`mov 0x8(%rax),%rdi`，其前一条从第一个参数指向的位置读取rax；
原调用分支还引用调试字符串`Start to if-condition:`。因此最后日志的Inv行553不一定是实际出错语句的位置，
应检查内层for退出到后续if的状态转换和外层do重入。旧trace末尾还保留了先前尾部阶段的result_vec与新的nc快照。
这些观察提示状态容器为空或失效的可能性，但当前回溯没有寄存器，**尚不能确认NULL、具体字段或根因**。
回溯只有少量帧，VmStk=132KiB、VmPeak约29GiB，未支持“深递归耗尽栈”的旧猜测；没有再盲目增大内存/栈。

## 有效的最小对照与注释候选

复用QCP-006记录中的W08 pK6形状。诊断使用固定64位size_t，所有下列对照的C tokens完全相同：

|诊断|QCP结果|
|---|---|
|nested_baseline：外层do、内层带Inv的for、之后if|-11|
|nested_live：仅在两层Inv补c0当前值绑定|-11|
|在for后if前加`emp which implies emp`|0|
|把同一恒等注释放在内层Inv前|-11|
|把同一恒等注释放在作用域退出前|-11|

原始记录：runs/msg17-tiny01、runs/msg17-barriers01。每次均不足一秒；这些QCP返回值是前端生成结果，不是整核证明。
旧pK8也前端成功，但它同时改了多个C位置，只作历史正控，不拿来作单变量因果结论。
另外标量Assert遗漏n的例子返回rc=1；补n绑定或改为保留frame的局部恒等注释均返回0。
这区分了QCP-007的局部值丢失症状与当前位置敏感的QCP-006形状，没有把所有崩溃都归于同一原因。
未通过改C变量名测试同名shadowing，也没有认定它已被排除。

实际改动仅在 pkg/proof/templates/igemm-neon-functional.c 的已签字`k=k;`之后、`if(k!=0)`之前加入：

```c
/*@ emp which implies emp */
```

新增目标是实际QCP生成的`TT && emp |-- TT && emp`。Root/AnnotationIdentity.v已从源码编译，
runs/msg17-identity-proof01将小例子实际生成的VC直接用该定理关闭；独立consumer的Print Assumptions为`Closed under the global context`。
它是有证明义务的恒等注释，不修改C控制流或输入域，也不是新intrinsic合同/未证明策略。
注释生成脚本同步更新，所有kernel C tokens及原有合同逐字不变。

## v1.21.0 / v1.6.5 迁移

旧包和报告完整保留在 runs/msg17-before/。新规则工具及统一库按MSG-17a要求钉住；
库清单逐文件核对，包含清单本身列出的缓存文件。旧库已经移出当前pkg。
NEON库相关文件与v1.6.2字节相同；RVV更新包含模型追加和无序stride-store合同，未覆盖或改写官方合同。

runs/msg17-repin-token-identity.json逐一核对四份新lowering、两份已签字补丁后的完整C tokens：全部与旧版相同。
补丁SHA仍是原签字对象，fuzz=0重放；ledger登记新base/结果SHA及旧版本沿革，不请求重复签字。
迁移bootstrap只作诊断；正式prepare_original.py保留严格哈希检查，runs/msg17-lowering-strict01 rc=0。
首次复制遗漏清单缓存、遇到复制件只读权限的问题均在启动正式严格检查前修正；没有修改共享只读库。

- 新模型源编译：39模块，24 consumer、156项独立查询通过，285.553秒，rc=3。
- 旧可复用命题：955模块在新库下重新编译，无失败，525.572秒；不继承为当前Cbody已证。
- 四个复用根的918个字段独立STANDARD审计通过，32.324秒，rc=3。
- 六个生成目标均已在新版本下重新准备并更新unit SHA；没有使用旧版本冻结SHA蒙混新输入。

## 实际候选运行及边界

runs/msg17-igemm-functional01 使用不缩小输入域的完整原版A、当前库与恒等注释：
qcp_rc=124，1703.949秒，1700秒外层限制，128GiB有限预算；
没有生成完整goal，也没有越过原来约36分钟才出现的原生崩溃。**超时不能证明候选修好，也不能证明候选错误。**

受限诊断N=9、KC=4、KS=8只用于定位：首次在qcp_assert前提处理时退出；
第二对照切掉assert检查前缀并把常数事实保留到Inv，两侧均180秒超时。
这些诊断源不属于正式pkg输入，不用于全域证明，没有因此缩小实际kernel合同。
没有对同一失败VC连续盲重试三次。

当前主要候选unit SHA：`777ff45cd8bc706234ca0db72ffdc0566262005f62be14e3858e15ef8a3b3be2`。
重建预检在 runs/msg17-supervisor-preflight（只准备，QCP未执行）。

## 需要监督者的完整长跑

本地有界诊断未完成；完整运行以6小时有限预算交监督者。run-dir必须不存在：

```sh
python3 pkg/proof/supervisor_long.py --jobs 32 --target neon-igemm-functional --run-dir runs/msg17-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
```

若仍SIGSEGV，新调试脚本在原有bt/映射外补充寄存器、siginfo、故障指令和状态容器内存：

```sh
python3 dev/msg17/gdb_run.py --source-run runs/msg17-supervisor-long01/unit --run-dir runs/msg17-supervisor-gdb01 --seconds 21600 --memory-gib 128 --stack-mib 8 --execute
```

gdb_rc不能等同于qcp_rc；调试输出始终formal_complete=false。脚本沿用已确认可由监督者执行的gdb流程；
本环境ptrace限制未被绕开。本轮不运行超过2小时命令，若需C改动仍先交FIX-PROPOSAL。
完整生成成功后才检查实际Coq字段、公共caller及Bopt链；目前不得把任何部分检查改成rc=0。

## 部分门禁与搬移

当前新版pkg的 runs/msg17-check01 正在从空目录重放；正式整核门禁仍缺实际Cbody、caller和完整B1/调用闭包。
本轮门禁与只复制pkg的搬移结果会在完成后补录。此前报告见 runs/msg17-before/REPORT.md。

门禁check01的copy配置曾因90秒墙钟限制超时（其余组件通过）；同一已编译QEMU配置单独重放，
0.025秒返回0、44736次lane检查。所有新旧生成helper头的C tokens一致。
将copy runner的外层有限墙钟统一设为300秒，未改测试内容、配置数、编译前提或判据；
check01保留rc=1，重新封存后check02从空目录重跑，不将单配置重放冒充完整门禁。

check02已完成新版部分门禁：rc=3，602.263秒，diagnostics_passed=true。
原版反例、条件差分、严格lowering、39模型/156查询、基础数值支持、copy helper全部重新通过。
当前只复制pkg到/tmp/c03-msg17-relocated/pkg后重跑同一入口；源码及ledger与本地相同。
搬移候选重建预检已核对相同unit SHA，记录在runs/msg17-relocation/target-preflight.json。

## 本轮最终状态

新版当前包的只搬pkg部分重放已完成：rc=3，451.029秒，diagnostics_passed=true，formal_complete=false。
全部诊断组件在搬移目录重新通过，567份文本/源码记录已封存至runs/msg17-relocation/replay-evidence.tar.gz并登记SHA。
本地及搬移ledger逐字相同，1349份包文件最终身份复核通过；本轮无遗留运行。

摘要在runs/msg17-summary.json。已建立小复现的注释绕法与严格新版本包；
实际完整IGEMM候选尚未完成生成，正式整核/caller/Bopt链未闭合。
按MSG-17a和E1-COMMON的长运行交接要求，下一步是监督者执行上文冻结候选的6小时命令，
不能把已通过的局部证明、955个旧命题或rc=3部分门禁登记为实际整核等价。

## MSG-20 restart (2026-11-13, work in progress)

已完整读取 MSG-20、E1-COMMON、BRIEF、前任REPORT及FIX-AUDIT；遵守原版kernel、C-017b、两份签字补丁、规则工具1.21.0和统一库1.6.6要求。
本轮开始前的完整包及报告保存在 `runs/msg20-before/`，没有覆盖历史证据。

监督者的 `runs/msg17-supervisor-long01/generation-status.json` 最终记录 qcp_rc=0、2547.001秒；
`execution-status.json` 是启动快照，不能把其中 running=true 当作当前进程。
原生成结果有641个真实IGEMM内部字段，尚无整核完成结论。
`msg09-gemm-functional02` 和RVV三路只有临时goal和启动快照，没有终态记录，不能登记生成成功或推断退出原因。

迁移1.6.6：完整复制并逐项校验共享库SHA256SUMS；移出当前包中的1.6.5，保留历史备份。
库差异见 `runs/msg20-library-delta.json`。NEON库及所有合同头不变，RVV模型追加变化需重新编译。
`runs/msg20-lowering01` 严格lowering rc=0，签字补丁字节不变、fuzz=0重放；没有bootstrap放宽哈希。
`runs/msg20-source-identity.json` 核对四份冻结原版、GEMM/IGEMM注释模板及公共spec的全部C tokens及With/Require/Ensure逐字相同。
初次v1.6.6的IGEMM预处理输入与监督者成功输入逐字相同（SHA 777ff45c…），因此旧641字段可作为当前模型下的诊断基线。

实际VC检查发现 `test_neon_which_implies_wit_2` 的局部注释遗漏入口已有的0<N：
生成目标无任何N范围前提，却要求游标初始化事实对所有整数N成立；N=-1不成立。
这不是C反例，也没有加新条件。只在局部注释两侧显式携带函数Require已有的0<N，
C tokens及公共Require/Ensure不变，沿用原有 `ig_cursor_initial` 的准确前提。
新注释输入SHA `0a9f6d51ea25c27e43acd4552c93471c5e775de4805ef9d81c2704b36351af61`；
注释生成脚本同步更新，新版本完整生成正在 `runs/msg20-igemm-functional01` 运行，单次上限7000秒、128GiB。
这份新候选必须重新完整生成和逐字段证明，不能把旧候选的局部结果拼成整核成功。

当前并行准备 `runs/msg20-models01`（新库模型、策略、独立假设审计）及旧641目标的实际Coq字段诊断，
所有状态继续保持partial=true、formal_complete=false。本段是工作中快照，后续结果另补。

### MSG-20 actual formula diagnosis and consolidated candidate

上面的首个0<N修正候选已主动撤回（`runs/msg20-igemm-functional01/administrative-stop.json`，exec进程组SIGINT、wrapper退出130；未获得QCP终态，不登记为超时、崩溃或证明失败）。
逐项阅读实际目标后，另发现两类同源的局部上下文缺项：

- mixed-load→prefix-load 的which-implies只保留关系和寄存器，丢了证明Zlength(L)=m所需的返回前缀资源；
- input_mapping相关which-implies未携带Require已有的Zlength(Refs)=KS/8，无法用其索引范围推出映射表内的事实。

现在统一只改注释：游标初始化携带0<N；相关输入映射局部切点两侧携带列表长度；prepare_neon_units.py生成mixed转换切点时保留返回的FloatArray.full和undef后缀。
没有改库合同或公共Require/Ensure，没有修改kernel语句。混合窗口转prefix的实际小例子：
`runs/msg20-mixed-cut02` QCP=0，实际which-implies的Coq证明=0（`proof-status.json`），使用官方ld1q_f32_mix_iff_part及full_Zlength。
首个小例子的typed-pointer字节偏移和首次证明的自动重命名问题均保留失败记录，后续分别更正；没有改实际kernel。
纯Coq游标反模型及修正前提证明在 `runs/msg20-cursor-facts01`，两个查询均Closed under the global context。

6个目标均已重新预处理（`runs/msg20-targets/preflight.json`）：
- IGEMM功能候选新SHA d97d8e86c51069aece75e679326ed4169052d656d7ad41cf4ee1625983db0a5b；
- GEMM NEON新SHA ca3a61a6e949daa91a3a0cc19086446b0b7a3f081fde9c2f9dbfa61cf77c0c51；
- RVV GEMM三个VLEN与前次相同，仍需完整生成/证明。

`runs/msg20-models01` 已完成：39模块、24组独立查询与策略审计全部通过，435.045秒；rc=3，仍属支持模型。

### Actual IGEMM baseline proof work

旧完整生成的641个字段，首轮runner缺少导入导致sac scope报错，已中止并修正runner头；这不是逻辑反例。
修正runner后 `runs/msg20-igemm-fields02` 对全部641字段完成检查：404成功、237未关闭，379.891秒。
针对性检查另外关闭31个真实which-implies字段、6个真实safety字段，合并后共441个不同字段有Coq证明。
6个安全字段用Arch64.ptr_size_Z=8的定义展开、常量Z.land计算关闭；不加架构公理。
其余200个基线字段包括上述缺项注释的不可证局部目标和待处理的数值/几何/结构目标，不能称为整核通过。

成功源码已封存为 `pkg/proof/reuse-igemm/`（441字段、446模块），只作为可复用的部分证明；
manifest的roots为空，formal_complete=false，不伪造完整VC_Correct实例。
`replay_neon_support.py --bundle igemm` 可在新模型下从源码重编译；独立审计入口为 `audit_igemm.py`。
当前 `runs/msg20-igemm-replay01` 正在重编译；后续必须对新完整生成逐项进行Coq类型连接，不能把基线partial状态拼成新候选通过。

### Current bounded generators and Bopt IGEMM development

以下完整生成均为新目录、单次7000秒有限预算（并行配置32；NEON每进程128GiB，RVV每进程32GiB）：
`runs/msg20-igemm-functional02`、`runs/msg20-gemm-functional01`、
`runs/msg20-rvv128-functional01`、`runs/msg20-rvv256-functional01`、`runs/msg20-rvv512-functional01`。
目前没有终态的运行不得宣称完成。超过2小时的单次命令仍交监督者。

Bopt IGEMM以前没有功能生成器。本轮包外 `dev/msg20/igemm_rvv.py` 保留全部普通C tokens，
覆盖3个输出循环、3个entry循环、5个深度循环、38个权重载入、7个输出store，仍属开发候选。
短诊断先修复策略声明顺序、用已定义ig_cursor避免QCP的顶层断言分支数量错配；
再用存在量化的深度快照Q代替“地址内含自身索引”的切点，避免QCP替换把同一表达式越嵌越深。
这些均只改注释，未新增内核条件或公理。多个标量声明仍保留同一C行，以不相交的四个cell和前后数组片段作局部视图。
当前probe04有120秒有限诊断预算；其结果不进入正式等价结论。

### MSG-20 checked partial replay, gate extension, and long command

`runs/msg20-igemm-replay01` 已从包内源码编译全部446模块，0失败，247.862秒，rc=3。
`runs/msg20-igemm-audit01` 对441个字段做独立STANDARD查询，全部通过，20.794秒，rc=3。
包的重放manifest已补全unit_goal→Layouts依赖边；源码字节未改，完整门禁将用该依赖图重新编译。
门禁现在同时重编译955个旧GEMM支持模块及独立审计、441个IGEMM实际部分字段及独立审计，仍明确返回3而非0。
`runs/msg20-check01` 从空目录执行，外层7100秒有限预算；正式整核仍不完整，不会因部分字段通过改成0。

进一步诊断在包外关闭 `test_neon_partial_solve_wit_16_pure`，以及17/19两个mixed窗口调用字段。
对应源码和日志分别在 `runs/msg20-normalized-sample01`、`runs/msg20-mixed-fields01`。
后两个字段利用 `dev/msg20/support/MixedViews.v`：从已检查的exact_array策略13/14逐步提取的双向资源引理，已编译，假设仍为STANDARD。
它们尚未合并到门禁正在冻结检查的包；不能把441字段的审计扩大宣称到这些新增字段。

Bopt IGEMM probe06：qcp_rc=124，120.250秒；已越过初始权重/entry指针/标量输入并进入首个深度循环，未生成完整goal。
probe07使用相同预处理单元，600秒有限诊断预算，日志直接落盘。
此前Q快照不能在其他注释中直接作为自由逻辑变量使用，已撤回该写法；当前使用地址差值，但不加入导致自代入的“地址=含自身的表达式”等式。
因此原有关于“Q快照”的说明只描述历史诊断，不是最终候选。

Bopt IGEMM完整目标有38个RVV权重载入、3组entry循环与5个深度循环，比当前NEON生成明显更大；完整生成按预计超过2小时交监督者，不在worker内运行。
三个版本的只准备检查已完成（全部C tokens与规则工具原输出相同），builder SHA256：
`30a7c020e4d647354ecd8750a51bef5a3374fb5a0df01e2eaa758af3df038fee`。
预处理unit SHA：
- 128：`0b7ed5b874288c4b32f1df1549bf0b9b8c7d663f11224d84bd51928007ea640a`
- 256：`1c38bb7532f7302018313c5a2bf4ad83eb2db14e82ac8557611c32e48f241c16`
- 512：`b00d1f762bde4040be96292e14a38cacd1ac908fbd962293e7f0a38ff7a9528a`

从本work目录运行，run-dir必须不存在（当前是包外开发生成器，尚未作为完成包的运行依赖；后续交付需放入包内）：

```sh
python3 dev/msg20/igemm_rvv.py --jobs 32 --lowering-dir runs/msg20-lowering01 --run-dir runs/msg20-igemm-rvv128-supervisor-long01 --vlen 128 --seconds 21600 --memory-gib 128 --supervisor-long --execute
python3 dev/msg20/igemm_rvv.py --jobs 32 --lowering-dir runs/msg20-lowering01 --run-dir runs/msg20-igemm-rvv256-supervisor-long01 --vlen 256 --seconds 21600 --memory-gib 128 --supervisor-long --execute
python3 dev/msg20/igemm_rvv.py --jobs 32 --lowering-dir runs/msg20-lowering01 --run-dir runs/msg20-igemm-rvv512-supervisor-long01 --vlen 512 --seconds 21600 --memory-gib 128 --supervisor-long --execute
```

长跑只生成目标，不证明Coq目标或caller。所有worker本地单次命令仍限在2小时内。
成本记录保留每次argv、rc和seconds；本会话token/API费用不可观测，记未知。复用避免重写大部分数百份结构字段及窗口/FMA引理；未做无复用对照，不虚构精确节省时数。


### MSG-20 RVV 注释配对诊断与包内长跑入口（取代此前 dev 命令）

RVV GEMM 原候选三路运行已主动撤回（SIGINT，rc=130，各有administrative-stop.json），不是语义反例或生成成功。实际目标暴露 QCP 对析取式循环不变式按C分支顺序配对的问题：`nc<=8` 的分支被配到 `nc<8`，遗漏合法 nc=8。`runs/msg20-vl-counterproof01` 已用Coq给出该内部split义务的nc=8反模型，Closed under the global context。原始数学析取本身包含8，不能据此缩小kernel输入域。

只将内部Inv的析取改写为 `vl == Z::min(nc,8)`，C tokens不变。三路preflight通过，unit SHA登记在 `pkg/proof/generation-targets.json`。128位600秒probe `runs/msg20-rvv128-vlmin-probe01` rc=124，600.446秒，无完整goal；不能当作证明成功。

Bopt IGEMM生成器现已纳入 `pkg/proof/prepare_igemm_rvv_units.py`，三个包内prepare检查成功；只复制pkg到 `/tmp/c03-msg20-portable-preflight/pkg` 的prepare检查得到相同128位unit SHA。该检查只验证准备阶段可搬移，不是要求的完整搬移门禁。probe07为600秒rc=124，无完整goal。

需要监督者从本work目录运行以下预计超过2小时的生成命令（run-dir必须不存在）。每条命令重做包内strict lowering并核对预期unit SHA；6小时有限预算、128GiB生成内存，生成仍明确rc=3，不是Coq整核证明：

```sh
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-128 --run-dir runs/msg20-rvv128-vlmin-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-256 --run-dir runs/msg20-rvv256-vlmin-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-512 --run-dir runs/msg20-rvv512-vlmin-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-128 --run-dir runs/msg20-igemm-rvv128-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-256 --run-dir runs/msg20-igemm-rvv256-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-512 --run-dir runs/msg20-igemm-rvv512-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
```

旧641字段中 `test_neon_entail_wit_2_1` 的4次FMA循环保持已在 `runs/msg20-fma-suffix01` 关闭并纳入上述447字段。它复用已证明的PackedLoad、InputBroadcastTotal及ReadGeometry，不增加intrinsic合同或公理；当前642目标必须另作Coq连接。


### MSG-20 当前 A 侧字段重连终态与源码归档

- GEMM：`runs/msg20-gemm-actual01` 对616个匹配字段做Coq转换，616通过、0失败，278.890秒；267字段未匹配。`runs/msg20-gemm-current-sample02` 再证4/8（4个失败），`runs/msg20-gemm-current01` 再证168/259（91个失败），389.271秒。合计当前883字段中788已证、95待证。新混合载入合同引入了额外返回变量；按实际part-load关系重连变量后，bias初始化可重用旧模型。所有连接均由Coq检查，不用名称/指纹匹配直接判成功。
- IGEMM：`runs/msg20-igemm-current01` 对未通过转换的429字段重跑旧脚本或通用脚本，253通过、176未过，1265.242秒；加此前213转换，第一轮466/642。`msg20-bias-current02` 的2个bias、`msg20-fma-current03` 的1个FMA保持、`msg20-current-shape01` 的1个包装、`msg20-current-resource02` 的1个资源转换、`msg20-current-cursor01` 的1个入口游标、`msg20-current-mixed-sample02` 与`msg20-current-mixed01` 的10个mixed→part切点、`msg20-current-resources01` 的17个资源视图字段、`msg20-current-mapping02` 的7个输入映射字段全部通过。合计当前642字段中506已证、136待证。

两份归档分别为 `pkg/proof/reuse-neon`（1746模块）与 `pkg/proof/reuse-igemm`（965模块）。manifest中historical字段与current_fields分开；current_generation保存当前完整raw goal及注释unit SHA，current_pending列出全部待证字段。当前字段的独立审计会同时检查常量具有当前实际goal的类型，并查询其STANDARD假设。IGEMM历史447字段仅作支持，不能重复计入当前506。

重试分类：GEMM sample01的旧返回变量编号不再适用，sample02已按实际part关系重连；仍失败的4字段未再次批量重试。IGEMM bias/FMA脚本因新版末尾增加3个既有地址上界前提而少做intros，补齐后通过；partial13新增_pure→_aux包装，显式展开后通过。mixed切点复用小例已证模式，需要显式Import NeonLibFacts及保留资源；第一次匹配失败已保留日志。mapping/pointer第一次脚本拼接漏空格造成Coq语法错误，属于生成脚本错误，不是逻辑反例；修正后mapping7/7通过。pointer6项仍失败，已停止同形重试，见 `runs/msg20-current-pointer02`。

后续可直接定位的剩余项：pointer which11/13/36/38/56/58需要展开实际StorePtrAsElement使用的ptr_size_Z别名，并处理sepcon顺序；目前只化简Arch64.ptr_size_Z未触及隐藏别名。输出which39/40/42/43/46/47/49/50/52/53对应已有out_state_open/out_state_close与store{4,2,1}_window，但尚未连接。其余纯事实、循环/返回连接的完整字段名称见manifest与 `runs/msg20-current-reconciliation.json`。timeout只登记为未证，不当作反例。

更新包的空目录诊断门禁为 `runs/msg20-check02`，外层7100秒有限预算；终态结果另列。当前仍无完整kernel实例与Bopt目标/公共caller闭包，所有partial入口必须保持rc=3。只有正式完整门禁rc=0后才执行要求的只复制pkg的完整搬移复验；此前/tmp检查仅是prepare阶段。

`msg20-check02` 已主动SIGINT撤回（130）：补查发现历史spec.c中单个`[VEKTO-C-候选]`中文标记。已仅翻译为`[VEKTO-C-candidate]`，公共With/Require/Ensure字节和普通C tokens均不变；门禁新增对全部C/头/patch的中文扫描，55文件检查通过。此次不是证明反例或超时，已完成的分项记录保留。最新空目录门禁改为`runs/msg20-check03`。

`msg20-check03` 在模型/数值/原体检查通过后，GEMM源码重放暴露归档metadata遗漏旧Root模块的无前缀Require依赖边，出现PackedGeometry/GroupGeometry/PointerSlot先后次序错误。已主动撤回（130），从精确旧manifest恢复全部历史边，并补全Root Require解析。所有.v源码字节与命题均未改。下一轮先用已通过模型做两组定向源码重放与审计，确认归档次序后再执行完整诊断门禁。

恢复依赖后，`runs/msg20-igemm-replay-current01` 从源码重编译965/965模块，0失败、547.9秒；`runs/msg20-igemm-audit-current01` 独立审计历史447与当前506字段全部通过，49.971秒，仍rc=3。总入口最新空目录运行是`runs/msg20-check04`，仍只允许partial诊断结果。

定向重放/审计现均有成功终态（所有入口仍partial rc=3）：GEMM 1746模块、667.583秒，历史918查询全过、28.740秒，当前788字段类型连接及STANDARD查询全过、35.252秒；IGEMM 965模块、547.941秒，历史447与当前506字段独立审计全过、49.971秒。没有继承未重编译的通过状态。


### MSG-20 最终交接：总入口未通过，保留原始信号终态

最新 `runs/msg20-check04` 已自然结束：rc=1，411.252秒，formal_complete=false，diagnostics_passed=false。models、strict lowering、原版反例、C-017b样本、数值支持均通过；copy分项未通过，所以总入口没有执行后面的两组源码重放/审计。后者已分别由上述定向空目录重放与独立审计完整验证，不拼接成一次总门禁成功。

失败配置是copy helper普通差分 `f32-igemm-minmax-rvv-O2-q7_v512_tail1`，旧QEMU返回-11，stdout/stderr均空；没有值不匹配witness。前三轮check01/check02/check03同配置输出25728且copy44配置通过。证据与静态检查见 `runs/msg20-copy-terminal-diagnosis.json`：四轮规范化harness相同；ELF的.text/.rodata/.data逐字相同（整体二进制SHA因其他section而异），.text SHA为51db775494ccb5bd21ce7a6dd9d174435aea204496830cb3ca01a061edf0d87c。静态数组为128个32位元素，VLEN512/m4/e32最大64元素，活动访问至多256字节，数组512字节。此信息不足以判定信号根因，也不构成kernel语义反例。未重新执行该native配置、未做可读范围异常实验、未跳过配置或自动重试掩盖失败。

需要监督者：检查已有QEMU执行异常及工具环境；从上文指定work目录执行六条预计超过2小时的包内RVV生成命令。六个长跑run-dir当前都不存在，可直接执行。不能换QEMU或放宽配置后冒称同一门禁通过。NaN原版反例继续保留，未加条件、未改kernel、未新增公理。

交接时再核验3125个包内文件SHA，全部匹配；ledger逐字等于check04检查版本，两组manifest与已重放源码/审计输入一致。机器可读状态在 `runs/msg20-handoff-status.json`。最新包未获得完整rc=0，因此没有执行要求的“仅复制pkg后完整rc=0”搬移验收；此前仅prepare阶段/tmp可搬移检查不替代它。


### MSG-23 原始终态诊断与修复依据

原始三份日志：runs/msg20-rvv{128,256,512}-vlmin-supervisor-long01/qcp.stdout及qcp.stderr。QCP rc均1、generation_complete=false；耗时分别4774.872、4789.935、4829.479秒，最大RSS分别29193308、29063040、29063536KiB，未将它们解释为内存不足。日志末尾7540->NULL：目标为store(p,v,float)，现有SEP中同一行值位于store(pointer_offset(p,0,sizeof(float),float),Znth(...),float)，并有FloatArray.missing_i。资源没有被Inv丢弃，失配来自borrow.scalar把直接解引用*ak0一律输出成store(ak0+0)。失败语句是128位单元1774行的float av0=*ak0,...，处于vl=8主块的k>0循环；并非vl=min(nc,8)尾路径。

源码生成器现在区分direct和indexed读取，覆盖20个直接读取、80个下标读取；直接读取前后各一处store地址被修正，共40处。三路完整输出各自与旧输出在将零偏移store规范化后逐字相等，全部With/Require/Ensure合同逐字相同，Inv未改。没有kernel C补丁、域收窄、新intrinsic声明或新公理。基线生成器、targets、ledger和三路诊断packet在runs/msg23-baseline；具体逐版本SHA及delta记录在diagnosis.json。

控制探测runs/msg23-address-probe01逐字提取原始四行标量C语句和前后四条借用注释，两份探测的C tokens和Require/Ensure相同，只改变借用地址形式。旧版复现同一raw-pointer/zero-offset失配，0.279秒rc1；新版0.597秒rc0并生成13字段。Coq证明分别在msg23-scalar-coq01/02/03、msg23-scalar-rows01，最终msg23-scalar-complete01构造完整VC_Correct实例，另起进程独立查询13字段的STANDARD假设并核验短名别名，全部通过。没有编译QCP的Admitted自动证明文件。这是实际标量片段的局部结果，未宣称原始kernel入口、完整循环或caller已证。

重试说明：最初9字段通过，资源拆分/重组需要同时规范化引理地址中的0*stride；重组长度事实曾发生局部名字重复，已改唯一名字。两个未修改的行折叠字段三次cbn尝试仍停在抽象iter_sepcon，随后改用库已证明的derivable1_iter_sepcon_l/r桥接fold_left，两个字段均关闭；未加战术timeout或公理。

扩大探测runs/msg23-remainder128-probe01提取真实case4完整k>0循环，从其原有不变式描述的任意入口状态进入；循环C tokens逐字一致，预算1800秒、内存32GiB，完整命令及来源行/hash在prepared-status.json，终态在status.json。它不替代原始kernel入口到该Inv的建立证明，也不替代完整kernel长跑。

### MSG-23 新长命令（从本work目录执行；run-dir必须不存在）

```sh
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-128 --run-dir runs/msg23-rvv128-address-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-256 --run-dir runs/msg23-rvv256-address-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-512 --run-dir runs/msg23-rvv512-address-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-128 --run-dir runs/msg23-igemm-rvv128-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-256 --run-dir runs/msg23-igemm-rvv256-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-512 --run-dir runs/msg23-igemm-rvv512-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
```

GEMM新unit SHA256：
- 128: `a43f61dd6c352f14c420abe3d53ab5ccda5e60bcce492e40c7e4a297da99a3db`
- 256: `65a544c744c258cbd9646d2c5e94720b744b3ff15306f7329c728f6a7c675c76`
- 512: `ff184982d03252d49d8363b6f9a54f649f5a9813472b850f36f9eb9ae7f87392`

IGEMM unit SHA256保持不变：
- 128: `0b7ed5b874288c4b32f1df1549bf0b9b8c7d663f11224d84bd51928007ea640a`
- 256: `1c38bb7532f7302018313c5a2bf4ad83eb2db14e82ac8557611c32e48f241c16`
- 512: `b00d1f762bde4040be96292e14a38cacd1ac908fbd962293e7f0a38ff7a9528a`

六个只准备结果在runs/msg23-{rvvVLEN,igemm-rvvVLEN}-package-preflight；prepared=true、qcp_executed=false、partial=true、rc=3。两种builder的128位profile仅复制pkg到/tmp/c03-msg23-portable-prepare后再准备，unit SHA一致；这只是prepare可搬移检查，不是完整搬移门禁。机器可读汇总为runs/msg23-preflight-status.json。

以上长命令均重做strict lowering、核对库/工具和unit SHA，默认只准备，加入--execute才运行；此处六条明确给监督者执行。worker未运行超过2小时的命令。即使QCP成功，generation入口也保持partial rc=3；所有Coq字段与public caller仍需闭合。原版NaN反例、C-017b和C-018条件、已签字兼容补丁及冻结C均保留。命令、rc、墙钟与QCP RSS有原始记录；本会话API费用无法观测，不虚构美元消耗或复用节省小时数。

MSG-23扩大探测终态：`runs/msg23-remainder128-probe01` QCP rc=0、647.885秒、最大RSS 2715516KiB；真实循环C tokens逐字一致，原始单元行1763–1802，已生成62个实际Coq字段。raw goal SHA为`175addb250ab239e5afa594e0bd51a6ed56a26ccac9ef8113059d4b454d2e36e`。没有把未证明的循环字段、原始入口Inv建立或完整kernel计为成功；只有控制标量片段的13字段有完整Coq实例和独立STANDARD审计。源/hash/argv/时钟/日志在上述目录及evidence.json，1800秒预算未加长。

MSG-23最终复核：3125个package_files哈希及v1.6.6官方SHA256SUMS全部匹配；相对本轮基线仅README.md、proof/rvv_borrow.py、proof/generation-targets.json三份包内文件改变（ledger重新封存）。所有C/头/patch文字规范检查通过，Python语法检查通过。六个新long run目录均不存在，命令可直接交监督者执行。机器可读交接为runs/msg23-handoff-status.json，partial rc=3、formal_complete=false。没有重跑与本次注释修复无关的旧QEMU native配置，也没有把上轮总门禁rc1覆盖为通过。


## MSG-24 实际终态、修复与边界

已完整读取 MSG-24-c03.md 和 E1-COMMON.zh-CN.md，继续按 wp-kernel-closure 的实际公式诊断方法检查，未使用子代理。三路 `msg23-rvv{128,256,512}-address-supervisor-long01` 的 stdout 末尾、stderr、generation-status.json 已亲读；完整 stdout 逐块计算 SHA。终态均为 QCP rc=1，耗时分别 6789.375、6807.463、6883.583 秒，来源完整单元第1832行、case4 主块第一次8-lane写回之后。

实际左侧 SEP 首项为 `FloatArray.full(c0_7444_value,vl_7445_value,rv_vse_f32_list(vl_7445_value,V_7810))`；右侧要求 canonical BC0/SC0/N0/nc 表达式、长度8。左侧确有输出资源，QCP 的匹配未使用已有 c0 与 vl 的等式。最小原始终态包、逐路日志 SHA 和 stderr 见 `runs/msg24-baseline/diagnosis.json` 与 failure-VLEN.txt。

包内改动仅 README.md、proof/rvv_functional.py、proof/prepare_igemm_rvv_units.py、proof/generation-targets.json，ledger 重新封存。GEMM 30处、IGEMM 7处 store-closing 注释改用 `exists (D:Z), D-canonical==0 && ... FloatArray::full(D,vl,...)`：先以 D 匹配真实 store 地址，再产生地址等式的纯证明义务，不修改 intrinsic 合同，也不把等式当公理。主块 progress fold 显式保留已有 `vl-8==0` 前提及 `vl==8` 后件，保证 vl 的局部资源继续存在。尾部外层 Inv 中 `nc==0 || delta==0` 改写为 `nc*delta==0`，指针差同理；这是 Z 上的逻辑等价编码，不增输入限制。

通用 `zero_product_guard`、`address_difference`、`store_witness_close` 在 `runs/msg24-witness-lemmas02` 编译通过；独立进程 Print Assumptions 与短名 eq_refl 核验通过 STANDARD，无新公理，无禁用公理，无战术 timeout；每个 coqc 外层240秒、16GiB。该桥接复用原 out_state_close 与 RvvVector.store_active_window，仍显式要求原 row/window 前提。它们不是对下表全部实际生成字段的证明。

### MSG-24 有限探测

所有 QCP 探测的单进程上限均为1800秒、32GiB，jobs=32。原命令、真实来源行、source-unit SHA、probe SHA、raw goal SHA、time-v/RSS 和 stdout/stderr 都已保存；机读汇总为 `runs/msg24-handoff-status.json`。

| 探测 | QCP rc | 秒 | 生成而尚未关闭的字段 |
|---|---:|---:|---:|
| 最终 GEMM128 case4 主块写回至外层 Inv | 0 | 150.672 | 121 |
| GEMM128 case1 尾部至函数 Ensure | 0 | 156.801 | 66 |
| GEMM128 case2 尾部至函数 Ensure | 0 | 313.318 | 106 |
| GEMM128 case3 尾部至函数 Ensure | 0 | 569.355 | 146 |
| GEMM128 case4 尾部至函数 Ensure | 0 | 852.031 | 186 |
| 真实最终 output_done 注释及 Ensure | 0 | 0.367 | 4 |
| IGEMM128 32列写回段 | 0 | 36.882 | 74 |
| IGEMM128 16列写回段 | 0 | 14.088 | 38 |
| IGEMM128 尾块写回段 | 0 | 7.427 | 21 |

主要证据目录为 `runs/msg24-final-main128-probe02/4-main`、`runs/msg24-epilogues128-probe05/{1,2,3,4}-tail`、`runs/msg24-igemm-epilogues128-probe02/{0,1,2}`。尾部与出口探测是从现有 k-loop Inv、k=0 的任意切点状态进入，保留真实 clamp/store/nc-update、do-while 后置 Inv、退出条件以及最终函数 Ensure。do-body 在该诊断中从退出切点开始，原有算术回边体未重放；不能当完整原函数或循环证明。最终候选的这五份 probe 源码与已运行版本逐字相同，见 `runs/msg24-final-tail-source-identity/comparison.json`。未编译 QCP 生成的 Admitted 自动证明文件。

重试记录：probe01 直接使用 C 指针表达式虽过第一次 store，却吃掉 c0 的局部资源；probe02 保持局部资源后，第二 store 的整数转换截断形状仍不匹配；随后改用地址见证，所有 store 均通过。probe03 发现主块 vl 在最终 progress fold 中丢失；probe04 保留 vl 后，主块通过，同时出口探测发现尾部 Inv 析取导致断言分支数不匹配；probe05 用等价零乘积编码后四路尾部均通过。最终审阅再显式补全 progress fold 的已有 vl=8 前提：直接等号触发过早代换而造成嵌套 advance 匹配失败（三路 final-main-probe01）；改用差为零的等价形状后，最终128位 case4 probe02 通过。通用引理第一次编译仅缺少 store_active_window 的隐式 n 实例，改为 eapply 后通过。每次依据新的实际失败公式更换局部处理，没有盲目重复同一 VC。

256/512 的写回与出口原型探测也曾通过（msg24-epilogues256/512-probe01）；这些原型尚未包含最终显式 vl 前提，故不冒充最终整核或最终三路完整生成结果。最终三路完整单元仅做包内重建与哈希检查，完整生成交监督者执行。

### MSG-24 新长命令（从本work目录执行；run-dir必须不存在）

```sh
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-128 --run-dir runs/msg24-rvv128-store-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-256 --run-dir runs/msg24-rvv256-store-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-gemm-512 --run-dir runs/msg24-rvv512-store-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-128 --run-dir runs/msg24-igemm-rvv128-store-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-256 --run-dir runs/msg24-igemm-rvv256-store-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-512 --run-dir runs/msg24-igemm-rvv512-store-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
```

最终 unit SHA256：

| target | SHA256 |
|---|---|
| rvv-gemm-128 | `141b71852326d24eb6fe6ce924cc32b467df34e78ca71da0e26d6bc3d116bb62` |
| rvv-gemm-256 | `eda7a7c3914985d2b2b5903922d1034bd1d4d104b0eddb56a6322d7417bbc164` |
| rvv-gemm-512 | `4c379a034a947e2a601e583c86140962aa89b915b56edc447337169d95b04eaf` |
| rvv-igemm-128 | `59d442861c46d6b809b2aca7ed295fbb74059d4374e812d8ffa8db3e43a1aa20` |
| rvv-igemm-256 | `3c9096581c610cf5857b97c7d0ebe04c237b4a07cd335e71107c68ddc0e3bc98` |
| rvv-igemm-512 | `fbd30aa178ab3aeef72311861dc8700d4e07464986dff82f0fe55eac64e9e736` |

六路最新包内预备检查见 `runs/msg24-current-preflight-status.json`：均 prepared=true、qcp_executed=false、rc=3，重做 strict lowering，校验钉住的库、工具和最终 unit SHA。`runs/msg24-unit-audit.json` 对六路核验普通 C tokens、入口 Require/Ensure 和完整 intrinsic 前缀逐字不变。55份C/头/patch禁中文、Python AST、3125个package_files和v1.6.6 SHA256SUMS均通过。

仅复制 pkg 到 `/tmp/c03-msg24-portable-prepare/pkg` 后，GEMM128与IGEMM128的 prepare 均通过、unit SHA与工作包一致，见 `runs/msg24-portable-status.json`。复制包的3125个pins也已核验；复制后仅同步最终 README 措辞和对应 ledger，生成输入未变。这只是准备阶段搬移检查，未执行完整搬移门禁。

没有运行上述新六小时命令，单次预计超过2小时的全生成交监督者。QCP成功也只表示生成结束，generation入口仍必须保持 partial rc=3、formal_complete=false。原版NaN位反例、C-017b/C-018、两个签字兼容补丁、统一库v1.6.6和规则工具v1.21.0保持不变；A侧788/883、506/642的已证字段数未增加。整核 RVV 字段及 caller 仍待关闭，未虚构新的整核分母。旧 runs/msg20-check04 的 rc=1 与 QEMU copy-helper 执行异常原样保留，本轮不重跑该无关注释诊断。API费用不可观测，不虚构美元数或节省小时数。


## MSG-25 诊断、注释修复与证据

完整读取MSG-25与公共要求后，复用GEMM的直接解引用寻址修复及上一轮诊断流程。三路 `runs/msg24-igemm-rvv{128,256,512}-store-supervisor-long01` 的 generation-status、stdout 实际终态窗口与 stderr 均亲读；完整日志逐块计算SHA。三路rc1、墙钟分别896.082、885.587、889.395秒，最大RSS约9.65百万KiB。故障位于完整unit第1742行：32列路径余项循环的 `const float va = *a0;`。SEP中明确有 pointer_offset(a0,0) 的元素与 FloatArray.missing_i，vmax/vmin/vacc0..3资源也都在；所需raw a0元素无法匹配，exist_mapping 为7068->NULL。原始最小终态、stderr和SHA在 `runs/msg25-baseline/diagnosis.json` 与 failure-VLEN.txt。

上轮IGEMM探测只覆盖输出写回，本轮补齐标量读取及其整个循环。只改 `proof/prepare_igemm_rvv_units.py` 的scalar cell地址选择：`*a0` 对应store(a0)，a0[i]仍对应store(a0+i)。共3个直接读站点，各前后两条注释，所以每个VLEN仅6处地址变化；8个scalar语句、38个weight load、7个output store的数量未变。把新版这6处store(a0)换回store(a0+0)，完整unit与冻结的MSG-24 unit逐字相同；`runs/msg25-unit-audit.json` 记录此检查。因此C tokens、入口Require/Ensure、intrinsic声明、全部Inv、输出注释、输入池与zero/offset映射合同均保持原样。GEMM三个targets也逐字未变。

### MSG-25 有限验证

旧/新标量片段逐字提取真实C读取及前后两条借用注释，Require/Ensure相同，没有新增kernel前提。原版对照重现同一错配，新版通过：

| VLEN | old QCP rc / 秒 | fixed QCP rc / 秒 |
|---|---|---|
| 128 | 1 / 0.173 | 0 / 0.212 |
| 256 | 1 / 0.165 | 0 / 0.241 |
| 512 | 1 / 0.221 | 0 / 0.255 |

三个 fixed raw goal 的SHA均为 `4e1a9396f1c6ebfc81e3e7c6645fd77f4d153fe564c8845f5052a5ccc3002d1b`，逐字相同。`runs/msg25-scalar-coq01` 首轮通过5字段，两个数组拆分/合并字段的quotient地址证明因 `fold i in *` 尝试折叠自身定义而失败；读日志后改为只在命名的quot_rem事实中指定表达式，`msg25-scalar-coq02` 两字段全部通过。`runs/msg25-scalar-complete01` 组装7字段完整VC_Correct实例并编译，再独立进程 Print Assumptions 与短名eq_refl核验，STANDARD全部通过。每coqc为外层240秒、16GiB，jobs32，无战术timeout、无新公理、无禁用公理；未编译QCP生成的Admitted自动证明。这只证明真实标量片段及其借用注释，不是整个IGEMM原函数证明。

扩大探测逐字保留完整 `while (a0 < a_end)` 的全部C循环体、原Inv以及scalar、weight loads、FMA和指针推进，按原有Inv描述的任意状态进入：

| VLEN / 路径 | QCP rc | 秒 | 生成且尚未证明的字段 |
|---|---:|---:|---:|
| 128 / 32列 | 0 | 157.269 | 58 |
| 128 / 16列 | 0 | 69.797 | 34 |
| 128 / 尾块 | 0 | 40.137 | 22 |
| 256 / 32列 | 0 | 154.575 | 58 |
| 512 / 32列 | 0 | 160.695 | 58 |

目录为 `runs/msg25-loops128-probe01/{0,1,2}`、`runs/msg25-loop256-probe01/0` 和 `runs/msg25-loop512-probe01/0`。每个QCP上限1800秒、32GiB，全部在预算内终态。完整argv、来源行、原unit/probe/raw-goal SHA、time-v/RSS和日志见各目录及 `runs/msg25-handoff-status.json`。探测没有固定A内容，也未排除zero/offset映射；仍须证明原始入口和调用者建立该Inv，不能把循环生成当作循环Coq闭合。

### MSG-25 新 IGEMM 长命令（从本work目录执行；run-dir必须不存在）

```sh
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-128 --run-dir runs/msg25-igemm-rvv128-address-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-256 --run-dir runs/msg25-igemm-rvv256-address-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-512 --run-dir runs/msg25-igemm-rvv512-address-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
```

| target | 最终 unit SHA256 |
|---|---|
| rvv-igemm-128 | `265020a5874300c3bb298b5296799e3bb9243098cf08a05cd3d40f08c0f3d0c0` |
| rvv-igemm-256 | `ebf7d4e60ab941978f8386806e8ea865d5649822ad12610dfafac6c1d1ee41bd` |
| rvv-igemm-512 | `45d5481e62ff686aedddd9ab8ecb53c4833d091af7f32a496f7493e5317601be` |

三路包内prepare均已执行strict lowering并核验统一库、工具与新unit SHA，prepared=true、qcp_executed=false、rc3，见 `runs/msg25-preflight-status.json`。仅复制pkg到 `/tmp/c03-msg25-portable-prepare/pkg` 后，IGEMM128的prepare通过且unit SHA一致；源包与复制包3125个pins全部核验。该结果仅为prepare阶段搬移检查，未执行完整搬移门禁。

包内仅README.md、proof/prepare_igemm_rvv_units.py、proof/generation-targets.json改变，ledger重新封存；官方v1.6.6 SHA256SUMS、Python AST与C/头/patch禁中文检查通过。三个新长跑目录均不存在，可以直接交监督者；本轮未启动新长命令，也未干扰监督者GEMM运行（观察时尚无GEMM终态报告）。

仍保留原版NaN位差异主反例、C-017b/C-018、v1.6.6库、v1.21.0规则工具与两个已签字兼容补丁。7字段局部结果不增加原A侧788/883、506/642统计；RVV完整字段及public caller仍未闭合。本轮状态partial rc3、formal_complete=false，旧msg20-check04总门禁rc1与无关QEMU终态保持历史记录，未重跑或改成成功。无API费用可观测数据，不虚构美元消耗。


## MSG-26 实际失败分类与 IGEMM 修复

沿用wp-kernel-closure的实际公式诊断方法，未使用子代理。MSG-25三路完整IGEMM失败墙钟分别1337.438、1331.788、1336.342秒，qcp_rc=1。原生stderr并非“Sep cannot be fully solved”，而是“entailment ... at line 1618 became inconsistent after solving”。第1618行是32列路径第一个 `while(a0<a_end_4)` 的入口Inv。右侧需要完整深度入口状态：p>0、ai推进后的关系、a_end/a_end_4的canonical地址、当前深度位置、四个w_i及rvv_acc_vec；左侧这些关系来源于已选择的input_address及原p-loop Inv，完整FloatArray.full/input_window_frame、PtrArray、packed_heap、标量参数、out_state与六个向量资源均在。因此未新增借用、输入条件、intrinsic合同或公理。三路原始stderr、右侧目标、完整日志SHA及最终语句索引保存在 `runs/msg26-baseline/`。

开发prefix `runs/msg26-igemm-entry-old01` 把同一真实do入口至内层Inv作为Assert检查，6.528秒rc0；这说明孤立入口可生成，但不能替代原循环重入。随后完整do对照确认历史上下文相关：`runs/msg26-igemm-do-old01` 1052.926秒rc1，复现对应入口Inv不兼容；`runs/msg26-igemm-do-merge01` 1077.327秒rc0，整个原始32列entry do-loop完成生成。两份探针删除新版唯一入口Assert后全文逐字相同，所以C、With、Require/Ensure和原Inv都相同；不是通过改变前提或避开分支取得结果。该do探针从原p-loop Inv的任意p>0状态进入，保留完整zero/nonzero分支、两种a0深度循环、p更新及原后置Inv，不是重跑以前已通过的单个余项循环。新增Assert清理继承的符号历史后，原入口Inv可继续生成；这是受控结果支持的工作假说，尚未定位QCP底层求解器判incompatible的单个纯谓词，不能解释为kernel反例。

生产修复仅在 `prepare_igemm_rvv_units.py` 三个entry do-loop起始处插入 `Assert exists V..., p>0 && <原完整p-loop Inv>`。第一次入口p=ks_groups>=1；回边由原Inv的p>=0和条件p!=0推出p>0。三个Assert都逐字复用其原后置Inv的全部标量联系、向量和堆帧，不改变Require、原Inv或输入域。逐路删掉这三个新注释后，完整unit与MSG-25 unit逐字相同，见 `runs/msg26-unit-audit.json`。

另以原函数局部向量声明生成的 `runs/msg26-igemm-cut-prefix01` 检查了函数入口到首个新增Assert的真实前缀，24.383秒rc0。此开发探针用N>=32选择所检查的原32列路径，后缀替换为诊断break；这个条件和诊断出口均未进入生产unit，不能当完整函数或域收窄后的证明结果。所有新QCP诊断为有限预算，主体对照1800秒/32GiB，prefix120秒，jobs32。真实argv、time-v、SHA和raw goals均保留。

## MSG-26 GEMM 时间与状态膨胀

三份六小时终态均qcp_rc=137、约21610秒，统一在case3、主块、四次深度展开的最后一组FMA/copy：128路最后语句为2226行 `qcp_p_copy_vfloat32m2_t(&vacc21,&qcpv_t108)`，256/512路停在2223行vacc20对应copy附近。所在循环为2102–2230行 `while(k>=4*sizeof(float))`。此前case4的主块及尾部已被处理；最大状态出现在case4尾部重新建立ak0..3/k时（约1896–1897行），784个存在变量、2888条纯事实、296个空间项、单份打印状态约230KB。128位stdout约545.6MB。详细计数与各源位置在 `runs/msg26-baseline/log-analysis.json`。

这些是源位置、日志字节和状态计数，不是耗时百分比：原日志没有逐语句时间戳。六小时time-v记录的CPU=0/RSS约2MiB仅覆盖被信号9终止的外层包装器，不能据此认定QCP空转、内存很小或发生内存耗尽。不能把日志量当精确profile。

参照c04 `development/25f/generate.py` 106–119行的显式活跃资源/语义历史Assert做了新实验。c04会枚举所有活跃向量与必要的精确计算历史；本轮先复用原功能Inv，在case3原完整unroll-loop体入口插入“原Inv + 已知k>=16”的单个Assert，C循环tokens与前后条件保持不变。两个probe都从原Inv的任意状态进入：

| 探针 | QCP终态 | 墙钟秒 | 最大RSS KiB |
|---|---:|---:|---:|
| baseline | 124 | 1801.994 | 15549788 |
| body-entry Assert | 0 | 790.297 | 11733184 |

目录 `runs/msg26-gemm-unroll-compare01/{baseline,merge}`。Assert版完成整段循环及VC生成，越过旧完整运行的最终copy点；基线1800秒仍未完成，预算相对差>2.27。该结果支持汇合切点能减少此切片的生成负担，不能直接推算整核会在何时结束。候选插入位置是原2102行while的body入口；后续最值得检查的汇合边界还有主k循环退出转余项、主nc循环退出转尾块、尾部do重入。每处都必须保留当前所有活跃局部单元和向量资源，不能只列功能数组后忽略仍存活的临时量。

该GEMM原型尚未集成生产包，原因是证明边界仍未闭合。尝试编译整个实际切片goal时，遇到原生成文件未定义的 `UndefStructPredvfloat32m2_t` 名称；未新增公理或伪定义绕过。随后逐字抽出新增Assert的实际 `entail_wit_2`（记录原raw-goal与所选definition SHA），明确选择第一个完整资源分支。纯条件均可处理，但最终还剩合成的by-value向量参数根单元帧：例如 `UIntArray.full(vacc21.s,...) * store(&vacc00,Ptr,&vacc00) * ... |-- UIntArray.full(vacc21.s,...)`。这些根单元来自开发probe的向量参数适配，未作为垃圾直接丢弃，也未改选较弱分支来伪称通过。第一次Coq失败属于整模块缺名，第二次实际字段检查保留上述未关闭目标，`runs/msg26-gemm-cut-inspect01`打印确切残余。故本轮GEMM新增Coq关闭信用为0；采用正式merge前必须补齐匹配的活跃帧/适配器证明及原生成结构谓词依赖。

原GEMM builder、三个GEMM targets和所有正在跑的 `msg24-rvv{VLEN}-store-supervisor-long02-12h` 均未修改；观察时三路仍无generation-status终态。继续保留监督者已启动的原12小时/64GiB运行。本轮只交接新的IGEMM命令，不擅自替换它们。

### MSG-26 新 IGEMM 长命令（从本work目录执行；run-dir必须不存在）

```sh
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-128 --run-dir runs/msg26-igemm-rvv128-merge-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-256 --run-dir runs/msg26-igemm-rvv256-merge-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
python3 pkg/proof/supervisor_long.py --jobs 32 --target rvv-igemm-512 --run-dir runs/msg26-igemm-rvv512-merge-supervisor-long01 --seconds 21600 --memory-gib 128 --execute
```

| target | 最终 unit SHA256 |
|---|---|
| rvv-igemm-128 | `1dece41237915128ca22b54c8d9fa7b2e0bbdf3d9a95fa1b8e61236a7c12f587` |
| rvv-igemm-256 | `470199c80bc7df3f641229433a8b1f31fa73ae86975f2d5aab19f932d5aae747` |
| rvv-igemm-512 | `3b4289979226bffb3d22b069a8f280ad27223ae3b3644d37097419026edbb67c` |

三路准备结果见 `runs/msg26-preflight-status.json`：重新strict lowering，校验原版、工具、v1.6.6库和最终unit SHA，audit.entry_merge_asserts=3，prepared=true、qcp_executed=false、rc3。只复制pkg到 `/tmp/c03-msg26-portable-prepare/pkg` 后，IGEMM128 prepare也通过且unit SHA一致；3125个复制pins全部核验，见 `runs/msg26-portable-status.json`。该项只是prepare搬移检查，不是完整搬移门禁。

包内仅README.md、proof/prepare_igemm_rvv_units.py、proof/generation-targets.json改变，ledger重新封存；GEMM builder/targets及所有其它原unit字节不变。官方SHA256SUMS、Python AST及55份C/头/patch禁中文检查均通过。三个新长run目录均不存在。原版NaN位反例、C-017b/C-018、两个已签字兼容补丁、v1.21.0规则工具与v1.6.6合同库不变；未重跑以前已通过的MSG-23/24/25微循环探针或原7字段标量审计。

机器交接为 `runs/msg26-handoff-status.json`。所有新循环/prefix字段及整核caller仍待Coq闭合，部分状态rc3、formal_complete=false；原A侧788/883和506/642未增加。旧msg20-check04的完整总门禁rc1和无关QEMU执行终态仍保留，未被本轮局部生成结果覆盖。未执行新长命令或完整搬移门禁。API费用不可观测，不虚构美元消耗。

## MSG-35：IGEMM 内核与公共调用链配对（进行中，不能视为完整结果）

遵守 MSG-35：没有修改或重启监督者的 GEMM R58 lowering/三路长任务目录。保留原始 NEON/Bopt、原版 NaN 反例、C-017b 和 C-018；未新增 intrinsic 合同或公理，也未改内核运行代码。

已完成：

- A 当前旧原生 Goal 的独立检查从 506/642 增至 **636/642**。新增字段经实际类型及 STANDARD 检查，存入 `pkg/proof/reuse-igemm/manifest.json`；`runs/msg35-a-archive03/status.json` 记录新增存档。剩余旧字段为四个 `entail_wit_12_*` 和两个返回字段。
- 旧 A 注释丢失部分 `@pre` 快照等式，四个重入 VC 的后件需要这些等式而前件未保留。只在 Inv/Assert 中补充真实入口快照：mr/nc/kc/ks/a/w/c/cm_stride/cn_stride/a_offset/zero/params。原有 Require、Ensure、intrinsic 合同和去注释后的 C tokens 完全相同。全快照原生生成在 `runs/msg35-a-alias-generation04`，64 GiB、7000 秒有限上限，尚未据此宣称完整 A 结果。包内构建器 `proof/prepare_igemm_neon_pair.py` 已重新经严格 lowering 产生逐字相同 unit，见 `runs/msg35-a-alias-builder01`。
- 仅 params 快照的完整原生生成 `runs/msg35-a-alias-generation03` 已 rc0，仍为 642 字段。其两个实际返回字段已闭合，并在 `runs/msg35-a-returns-alias02-audit` 通过独立类型和 STANDARD 检查；它不能代替全快照版本的完整模块。
- 三种 VLEN 的 A 公共包装、三种 B 公共包装、比较器，以及三种配对调用者，共 **10 个原生单元、177 个模块**，已分别编译完整 VC_Correct。存档在 `pkg/proof/igemm-pair/`。`runs/msg35-public-chain-replay01` 从存档源重新编译 177/177 并审计所有实际字段；`runs/msg35-public-native-replay01` 重新运行 QCP，10/10 raw Goal 与存档逐字相同。后续增加的 VSL witness 仍需纳入最终重放。
- `proof/igemm-pair/identity.py` 已验证每个 VLEN 的内核私有合同→公共包装声明、规范公共合同→包装、公有包装→配对调用、比较器→配对调用的逐字身份，及 Require/Ensure 变异拒绝。见 `runs/msg35-public-contract-identities02.json`。公共前提没有增加地址正值限制；新 `observe_pointer` 空函数体从已拥有的指针存储推出其类型范围，且它本身有完整 VC 证明。
- 比较器执行原始 C 相等或双方 NaN 的比较，26/26 实际字段闭合，包括两个返回 0 的不可达分支。`PairOutput.paired_public_posts` 将配对后件连接回双方规范 `output_done`。
- 原版 IGEMM 反例重新在 **22 配置、每配置 275 用例** 下复现，投影逐字比较冻结 `cex/expected.json`；`runs/msg35-archived-original01` 已通过。第一次作用域缩减未同步 expected 的 IGEMM 投影，因而门禁正确拒绝；未改冻结 expected，改为只投影比较后重跑通过。
- 原始内核、公共包装、指针辅助函数及比较器原函数体，在 **22 QEMU 配置、5874 个 C-017b 用例执行** 下通过；已存档 runner 再跑通过，见 `runs/msg35-archived-helpers01`。
- 配对调用者和比较器原函数体在主机上消费刚由两种 QEMU worker 验证的输出，**18 配置、4806 用例** 通过；见 `runs/msg35-pair-runtime02`。公共被调函数通过 ABI 代理重放各自 ISA 输出，明确不是混合 ISA 二进制链接。
- 原始工具生成的 `qcp_copy_*` 头文件及原函数体已执行，**22 配置、335680 lane checks**，见 `runs/msg35-copy-igemm02`。

仍须完成：全快照 A 原生 Goal 的四个重入字段、其余旧证明到新 Goal 的逐条 Coq 类型连接、完整 A VC_Correct、独立 IGEMM 门禁及仅复制 pkg 的完整搬移复检。现有 package ledger 在开发中仍需重新封存；此节所有局部通过均不构成 standalone IGEMM rc0。RVV R58 949/949 × 3 的监督者已接受结果保持不变。

重试纪律：A 参数快照生成 180/900 秒先后超时；原基线生成约 3272 秒，因此采用 7000 秒有限上限。四个 single-FMA 尾部目标改为显式计数几何和见证后 4/4 通过；不再继续盲试旧重入公式。证明连接首先定位到未实例化 ghost 参数及存在量，改用显式 forall 参数和经 Coq 检查的逻辑加强；纯诊断合成目标保存在 `runs/msg35-diagnostic-*`，未进入包、未计入实际字段。

MSG-35 后续分项复检：`runs/msg35-public-relocated01/status.json` 已记录 **scoped public relocation passed**。只复制当时已封存的 pkg 到 `/tmp/c03-msg35-public-relocated01/pkg`，从空目录冷编译模型和公共所需的最小旧支持闭包，再重编译公共 bundle 178/178、审计 10 个实际单元及见证、重生成 10/10 原生单元，并重新执行辅助函数与冻结原版反例。没有把这次分项搬移当成 private A 或完整 standalone IGEMM 的门禁结果。

配对运行测试现已改为读取与 QEMU workers **相同的 `igemm.in`**：按真实的 K、E、offset、stride、只读输入、零缓冲、NR8 packed weights 和参数分配主机数据，代理逐一核对全部调用参数和输出指针后重放对应 worker 输出。`runs/msg35-pair-runtime-protocol02` 在钉住的 `/usr/bin/gcc` 和全部编译前提下通过 18 配置、4806 用例。该改进避免了旧版主机代理使用占位输入；跨 ISA 的 ABI 重放边界仍明确记录，未声称混合 ISA 链接。

独立门禁沿用监督者已接受的原生生成工件，默认完整执行为 `proof/check_igemm.py --execute`：重新 strict lowering 并准备逐字相同的 A/B 单元、核对实际 raw Goal 哈希，然后冷重编译所有实际证明与完整接口，重新检查公共原生生成、合同身份/变异、STANDARD 和所有运行测试。`--regenerate-kernels --supervisor-long` 才额外重跑约 9550 秒/路的 R58 原生生成；此选项属于超过两小时的监督者任务，不作为重复已验收工作的默认要求。

MSG-35 完整 A 闭包已取得：完整快照原生生成 `runs/msg35-a-alias-generation04` 的 QCP rc0（3719.8 秒、64 GiB），导出 642 个实际字段。`runs/msg35-a-consolidated-actual04-02` 汇总 **642/642**；独立审计 `runs/msg35-a-consolidated-actual04-02-audit2` 为 **642/642 STANDARD + 精确实际类型**，完整 `C03Msg35ActualComplete.Complete.VC_Correctness` 编译 rc0。包内 `proof/reuse-igemm/manifest.json` 现记录实际 A body_closed=true；原 Require/Ensure 与所有去注释 C tokens 不变。旧参数快照、纯诊断目标和未采用的私有 BP 条件替代版本没有进入当前原生目标。

重放记录补充：批量生成器将一条零参数义务误按 forall 解析，控制脚本异常后部分已运行命令未汇总。`runs/msg35-a-transport-recovery04-01` 重新编译所有缺少退出记录的源文件并保存真实退出码；未用 .vo 存在代替成功状态。连接失败的字段改用既有证明脚本在同一实际 Goal 上直接重放。初次合并审计还发现父目录 -Q 映射覆盖子模块；将完整接口放入独立子目录后修复。审计器随后区分 stdout 的假设输出与 stderr 的目录警告，最终 642 条全通过；旧失败运行全部保留。

拷贝测试现针对实际 R58 新工具生成头执行，`runs/msg35-copy-final02` 为 **rc0、22 配置、335680 lane checks**。之前并发 Coq 池期间同一常规套件有一次 QEMU7 返回 -11，保存在 `runs/msg35-copy-final01`；对应 O2 `.text` 与之前通过的二进制逐字相同，静态核对本套件的数组范围后，在 Coq 池结束时完整复跑通过。没有更改 helper 体、跳过配置或增加自动重试。

最新封存 ledger：`6c9c9a246531d5f34de471570432c5916c536621aba3d1f03f6a4954211bdfae`，11733 个包文件；10272 个既有数学库、冻结源码和补丁文件保持原哈希。`runs/msg35-igemm-preflight01` 已通过严格 lowering、R58 lowering、A 新单元及 B 三路单元的逐字重建、私有/公共合同及签名身份检查，按预检性质返回 rc3。

当前正只复制这个 pkg 到 `/tmp/c03-msg35-full-relocated01/pkg`，从空目录执行完整 standalone IGEMM 门禁。结果见 `runs/msg35-full-relocated01`；取得 rc0 前仍不宣称完整搬移门禁通过。默认门禁重用监督者接受的 raw generation，仅在重新生成逐字相同的 unit 并核对 raw Goal 哈希后冷重编译全部证明。额外的原生重生成仍可用 `--regenerate-kernels --supervisor-long`，此项超过两小时，仅供监督者。

完整搬移门禁进度：复制包内 A 侧全部 **1765/1765** 源模块冷重编译通过（1969.3 秒），包含总 VC_Correct；随后独立类型和 STANDARD 审计通过，current_fields=642。RVV 旧依赖闭包也已 **2597/2597** 冷重编译通过（1229.3 秒）。当前重放 R58 三路实际字段与完整接口；其三个大目标模块已经从源码重新编译通过。上述均来自 `/tmp/c03-msg35-full-relocated01/full-gate`，不是工作目录缓存。


## MSG-35：独立 IGEMM 完整搬移门禁已通过（11-17 最终结果）

**最终结果：rc=0、passed=true、formal_complete=true、partial=false，作用域仅为既有 C-017b/C-018 下的原始 NEON IGEMM 与 Bopt RVV IGEMM（VLEN 128/256/512）。** 仅复制封存的 pkg 到另一目录、从空 run 目录执行完整独立门禁，17/17 组件成功；总墙钟 6720.565 秒（约 112 分钟），在 6900 秒外层时限内完成。主证据为 `runs/msg35-full-relocated01/status.json`、`final-summary.json` 和 `final-evidence/status.json`；完整实际 argv 已记录，run 位于 `/tmp/c03-msg35-full-relocated01/full-gate`。

冷重放结果：A 1765/1765 个模块、642/642 个实际字段及 STANDARD；RVV 历史依赖 2597/2597；R58 2856/2856 个模块、三路各 949/949 实际字段、三个完整 VC_Correct 接口及 STANDARD；公共链 178/178 个模块、10 个原生 Goal 逐字重生成、134 个实际字段及 11 项审计。24 项合同身份及 48 项前/后条件变异拒绝、C 签名和函数体清单全部通过。

本次同一门禁内，原版 NaN-bit 反例的冻结投影重新通过 C/QEMU 复现；公共 wrapper、observe_pointer、比较器、配对调用者及工具生成 copy 的实际函数体运行测试均通过。跨 ISA 配对测试仍是消费相同序列化真实输入并逐项核对 ABI 的主机重放，不声称混合 ISA 二进制链接。所有原 kernel C、intrinsic 合同、C-017b/C-018 和原版反例保持不变，无新公理、域收窄或语义修复。

源包与搬移副本的全部 11733 个封存文件已在完成后重新逐一核对，ledger SHA256 仍为 `6c9c9a246531d5f34de471570432c5916c536621aba3d1f03f6a4954211bdfae`，最终 gate status SHA256 为 `4940b63ee3f4d8a5a7a6a6fb43a5160aa2bdb0f8ff061ffe08ca27f23fc443f7`。未在通过后修改包内输入；包 ledger 的整体 partial 仍描述包含未闭合 GEMM 的总包，独立 IGEMM 结论以本次完整门禁状态为准。既有 10272 个模型/数学库/冻结源码/补丁文件原样复用，约占封存文件的 87.5%；该比例不是虚构的工时测量。

**监督者事项：本次 IGEMM 已完成，无需执行下方备用长跑。GEMM 仍由监督者原有任务处理，其目录和结果未改动。** 下文保留运行中进度及备用命令作为历史记录，不能覆盖上述最终结果。


已封存的输入 ledger SHA256 为 `6c9c9a246531d5f34de471570432c5916c536621aba3d1f03f6a4954211bdfae`。仅复制 `pkg/` 到 `/tmp/c03-msg35-full-relocated01/pkg` 后，已启动 `dev/msg35/relocate_full.py`，外层上限 6900 秒；过程和最终退出码见 `runs/msg35-full-relocated01/status.json`，各阶段证据在 `/tmp/c03-msg35-full-relocated01/full-gate/`。中间状态的 rc=1 是尚未完整通过的默认值，不是实际失败退出码。

本轮已实测通过：严格 lowering 与三个 RVV 单元绑定、模型重放、A 侧全部 1765 个源码模块冷重放（0 失败/0 pending）、A 当前实际 Goal 的 642/642 字段和 STANDARD 审计，以及 RVV 历史依赖全部 2597 个源码模块冷重放（0 失败/0 pending）。R58 的三个原生 Goal 已重新编译，2850 个字段/Complete 模块批次仍待汇总。独立 public chain 的 178 个模块、10 个原生单元、134 个字段和 11 项审计已经单独闭合并在搬移目录重放；这不冒充本次整个门禁的最终通过。

**需要监督者：** 按当前 R58 批次吞吐，完整冷门禁预计超过两小时。遵守共同要求，不在 worker 中启动超过两小时的单次命令。若本轮 6900 秒运行未完成，请在新空目录执行下列 12 小时监督者命令（不重新生成已接受的长耗时 B 原生 Goal，但会严格校验 fresh lowering/unit/raw-Goal 绑定并从源码冷编译全部实际 VC）：

```bash
cd /tmp/c03-msg35-full-relocated01/pkg
/usr/bin/timeout --kill-after=30s 12h python3 proof/check_igemm.py --jobs 32 --run-dir /tmp/c03-msg35-full-relocated01/supervisor-gate02 --execute > /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c03-gemm-igemm/work/runs/msg35-supervisor-igemm-gate02.log 2>&1
```

目标 run 目录必须不存在；若已存在请换新名字。只有最终 `status.json` 的 `rc=0, passed=true, formal_complete=true, partial=false` 才是独立 IGEMM 完整门禁成功。A/B kernel、public wrappers、comparator、product caller 和 public post 的证明均已归档；当前待验是整链冷重放及随后门禁内的原版反例、实际 helper/product body 和 copy 差分测试。原版 NaN-bit 反例、C-017b、C-018 均保留，未修改 kernel C、intrinsic 合同、spec 或输入域。此命令不触碰监督者 GEMM R58 目录，整个 GEMM+IGEMM 包仍不得宣称 formal_complete。

此次主要复用统一模型、历史已证义务和 RVV R58 原生字段证明；新写内容集中在 A 入口快照不变式、实际 Goal 对接、public/caller/comparator 的证明及封装门禁，避免重写既有数千个数学模块。详细计数、失败尝试和重试证据保留在前述 runs 中。


## MSG-39 stage 1: GEMM 192 GiB raw goals frozen

三路监督者 QCP 终态均为 0，命令中的实际 prlimit 为 192 GiB；每路实际字段 2833。原始 unit/raw Goal 的 SHA256、真实资源日志和批准例外已存入独立 `pkg-gemm/proof/reuse-rvv-gemm/r58-192/`。已批准 `pkg/` 的所有封存文件逐一核验，未修改。原版 A/Bopt 因 NaN bits 不等价仍为主结果；条件结果保持 C-017b/C-018。当前仅完成原生生成绑定和封存，证明/公共链/完整门禁尚未完成，不计作等价性通过。阶段状态见 `runs/msg39-bootstrap01/status.json`。

MSG-39 阶段 1 补充：独立 `pkg-gemm/proof/check_gemm.py` 的严格预检已通过，见 `runs/msg39-preflight01/status.json`（rc3，预检性质）。R58 lowering、三路 fresh unit 逐字重建和 raw/unit SHA 绑定共 7 项通过，记录 192 GiB 生成例外；耗时 11.56 秒。当前尚未取得整核 Coq/公共调用链通过结论。

MSG-39 阶段 2a：共享模型已从源码冷重编译 39/39，两个 StrategyCheck 接口及 24 项模型/策略假设审计通过（357.61 秒），见 `runs/msg39-models01/status.json`。开始并行编译三路完整 GEMM Goal、重放 A 历史支持闭包，并只抽取 IGEMM 的小型通用 helper 闭包源码重新编译，不继承任何 IGEMM 实际字段有效性。

MSG-39 阶段补充：`runs/msg39-original01` 的 GEMM 冻结原版反例投影已通过，未改 expected；`runs/msg39-helpers01` 的 18 个通用 helper 源码重编译通过。大 Goal 准备第一次因 Python 缺少 re 导入在调用 coqc 前退出（0.46 秒），真实失败保留在 stage2-controller01；修正导入后改用新目录 `runs/msg39-b-goals02`，没有继承任何证明计数。

MSG-39 实际字段首轮 A：新证明 45/95，独立精确类型/ STANDARD 审计 45/45。证据 `runs/msg39-a-generic01` 与 `runs/msg39-a-generic01-audit`；其他字段仍待证明，本项不是整核完成。

MSG-39 A 实际字段进展：`msg39-a-generic01` 对原 95 个 pending 的首轮新证为 45，通过 `msg39-a-generic01-audit` 的 45/45 实际类型和 STANDARD 独立审计。按真实公式补充 full_Zlength 与统一库 ld1q_f32_mix_iff_part 的连接，`msg39-a-which01` 的另外 10 个 which-implies 字段全部通过，独立审计 10/10。两组都针对原封存 A Goal（883 字段），未改 unit、Require/Ensure 或输入域；全体 A 及调用链尚未闭合。

MSG-39 A 历史闭包阶段已完成：`runs/msg39-a-support01` 冷重编译 1746/1746，0 failed、0 pending（1220.51 秒），含 788 个原当前字段的类型连接。另新增 45+10+15+1+3=74 个字段的 Coq 证明均针对同一原始 883 字段 Goal，尚余 21 个。45/10 两组已分别独立审计通过，其余新证明和 788 个基线字段正在独立审计；不据此宣称完整 A body。

MSG-39 A 存档阶段：788 个基线字段及 74 个新增字段全部独立通过实际类型与 STANDARD 审计。新 `pkg-gemm/proof/reuse-neon/manifest.json` 已存档 **862/883**，pending21；旧 `pkg/` 未改。只复制成功且已审计的证明源码与审计查询/日志，未复制 .vo，也未把诊断目标计入原生字段。阶段状态 `runs/msg39-a-archive01/status.json`。

MSG-39 RVV Coq 规模处理：三路原生单文件 Goal 编译均触及 1800 秒外层时限（rc124，约 1803 秒），见 `runs/msg39-b-goals02`，没有公式真假的结论，也没有声称内存不足。改用包内 `proof/gemm192_transport.py` 从原生 raw 按原文复制 Definition 及完整局部依赖，逐个校验 root alias 与原始 body 的 eq_refl 定义相等性，完整 VC_Correct 签名按原文保留。原 raw/unit SHA、192 GiB 生成例外和全部 2833 字段/路均保留；这属于 Coq 工件分块，不是 C 改写、合同修改或子集证明。检查完成前不记任何整核通过。

MSG-39 RVV 原生公式运输阶段已完成：`runs/msg39-b-transport01` 全部 **969/969** 个模块成功，0 failed/pending（676.87 秒）。每路原生 **5554 个 Definition、2833 个 VC 字段** 全部保留；逐字 Definition 闭包分块、全部原始 body 的 eq_refl 定义相等性检查、原文完整 VC_Correct 签名均已通过 Coq。内存上限为一般 Coq32 GiB、签名聚合64 GiB，未再执行 QCP。此阶段只确认全部原生公式与分块表示相同，不等于已证明这些 VC；已开始 RVV128 的新数值/资源字段证明，字段有效性仍须独立原生签名类型和 STANDARD 审计。

MSG-39 A 存档阶段：原已存档 862 个字段及本阶段 12 个新增字段全部独立通过实际类型与 STANDARD 审计。新 `pkg-gemm/proof/reuse-neon/manifest.json` 已存档 **874/883**，pending9；旧 `pkg/` 未改。只复制成功且已审计的证明源码与审计查询/日志，未复制 .vo，也未把诊断目标计入原生字段。阶段状态 `runs/msg39-a-archive02/status.json`。

MSG-39 运输工件存档：完整原生 raw/body 绑定的969个源码模块和18个通用helper已收入独立pkg-gemm，未复制编译缓存。原6个单文件模块保留为诊断来源；实际原生字段仍2833×3，当前本阶段仅检查并存档公式身份，未计任何字段有效性。见runs/msg39-b-transport-archive01/status.json。

MSG-39 A 存档阶段：原已存档 874 个字段及本阶段 3 个新增字段全部独立通过实际类型与 STANDARD 审计。新 `pkg-gemm/proof/reuse-neon/manifest.json` 已存档 **877/883**，pending6；旧 `pkg/` 未改。只复制成功且已审计的证明源码与审计查询/日志，未复制 .vo，也未把诊断目标计入原生字段。阶段状态 `runs/msg39-a-archive03/status.json`。

MSG-39 A 存档阶段：原已存档 877 个字段及本阶段 2 个新增字段全部独立通过实际类型与 STANDARD 审计。新 `pkg-gemm/proof/reuse-neon/manifest.json` 已存档 **879/883**，pending4；旧 `pkg/` 未改。只复制成功且已审计的证明源码与审计查询/日志，未复制 .vo，也未把诊断目标计入原生字段。阶段状态 `runs/msg39-a-archive04/status.json`。

MSG-39 A 存档阶段：原已存档 879 个字段及本阶段 3 个新增字段全部独立通过实际类型与 STANDARD 审计。新 `pkg-gemm/proof/reuse-neon/manifest.json` 已存档 **882/883**，pending1；旧 `pkg/` 未改。只复制成功且已审计的证明源码与审计查询/日志，未复制 .vo，也未把诊断目标计入原生字段。阶段状态 `runs/msg39-a-archive05/status.json`。

MSG-39 A 存档阶段：原已存档 882 个字段及本阶段 1 个新增字段全部独立通过实际类型与 STANDARD 审计。新 `pkg-gemm/proof/reuse-neon/manifest.json` 已存档 **883/883**，pending0；旧 `pkg/` 未改。只复制成功且已审计的证明源码与审计查询/日志，未复制 .vo，也未把诊断目标计入原生字段。阶段状态 `runs/msg39-a-archive06/status.json`。

## MSG-39：当前交接及需要监督者的长批次

主结果保持：原始 A 与原始 Bopt 因 NaN bits **不等价**。C-017b/C-018 下的完整 GEMM 条件等价性仍未完成；pkg-gemm 当前为 UNSEALED/partial，check_gemm.py 的预检 rc3 不是完整门禁。

A 的 883 个原生字段现已逐条证明并分别独立审计；完整 VC_Correct 汇总与全量再审计正在 runs/msg39-a-complete02，只有 final-status.json 的 a_body_closed=true 才确认本次 A 汇总闭合。三个输出资源字段的修正是先拆纯目标再做单向 mixed/full 转换；最后132字段显式重写已证明的权重地址等式。原 Goal/unit、C、Require/Ensure、输入域、intrinsic 库均未更改。早先资源前提快捷证明失败已保留，未计入有效字段。

RVV 三路原生公式：969/969 分块/原始 body 等同性模块检查通过，已连同18个通用 helper 源码存档；每路全部5554个 Definition、2833个原生 VC 和原文 VC_Correct 签名均保留。该阶段只证明公式身份，不证明 VC 有效性。RVV128 的首轮2347字段仍由有限5000秒控制器运行，其终态及独立审计见 runs/msg39-b128-initial01 与 -audit；活动状态 rc1 不应误读成终态失败。最新瞬时计数见 runs/msg39-handoff01/status.json，未把活动计数当作已存档审计结论。

需要监督者执行下一条单次长命令。已测 RVV128 在1991秒完成1088个选定字段的尝试（905成功、183失败）；据此两个剩余 VLEN 顺序首轮约8600秒，另需独立类型/STANDARD审计，预计超过共同要求的两小时界限。脚本已 AST 检查，所有969源码、模型、helper、工具和三路raw/unit哈希预检通过：runs/msg39-supervisor-b-prepare01，rc3、prepared=true、executed=false。本 worker 没有启动这条长命令。

```bash
cd /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c03-gemm-igemm/work
/usr/bin/timeout --kill-after=30s 6h python3 dev/msg39/supervisor_b_remaining.py --jobs 32 --run-dir runs/msg39-supervisor-b-remaining01 > runs/msg39-supervisor-b-remaining01.log 2>&1
```

目标目录必须不存在；若存在，换新编号。每个 coqc 仍有240秒外层限制和32 GiB内存限制；本命令不执行QCP，不需要再次192 GiB例外。它从新目录证明 RVV256/512 的全部选定 safety/partial 字段，逐条保留成功、失败与未选字段，并独立检查成功字段的完整原生类型及 STANDARD。正常完成返回rc3，绝不表示整核完成。后续仍须处理未证原生字段、三路完整接口、公共包装/比较器/配对调用者、实际辅助函数及copy运行测试，封存独立GEMM包并仅复制该包做完整搬移门禁。

已批准 IGEMM pkg 的 ledger SHA 仍为6c9c9a246531d5f34de471570432c5916c536621aba3d1f03f6a4954211bdfae；11733个封存文件再次逐一核验，0变化，见runs/msg39-original-igemm-pins-final01。全部 GEMM 新工件在 pkg-gemm/runs/dev 中，未修改监督者的生成目录。API金额及精确token不可观测，不虚构。

MSG-39 A 汇总重试：complete01 首次汇总遗漏原生签名 Include 的两个共享策略接口，Coq 正确拒绝（missing exact_array_strategy1_correctness）；未遗漏883个kernel字段。按既有完整模块模板加入已经冷编译及STANDARD审计通过的 CheckedExact / neon_array 策略证明后，在新目录 complete02 重试。旧失败完整保留。

MSG-39 A body complete: unchanged original Goal 883/883 fields, full native VC_Correct interface, all 883 exact types and STANDARD independently audited. No C/spec/domain/intrinsic change. Evidence runs/msg39-a-complete02/final-status.json. This closes A private body only; no complete GEMM A/B equivalence claim.

MSG-39 交接最终补充：runs/msg39-a-complete02/final-status.json 已终态通过，A private body_closed=true，883/883实际字段、完整原生VC_Correct（包括两个策略接口）和883/883独立精确类型/STANDARD审计均通过。pkg-gemm内A完整接口源码和manifest已存档；GEMM整个包仍UNSEALED/partial。上节长命令仍未执行，需要监督者，不能将A闭合替代完整A/B/public等价性。

MSG-39 supervisor first pass RVV256: 1775/2833 actual fields proved and independently audited. Still partial; native semantic fields, complete interfaces/public chain/runtime and portable full gate remain pending. Evidence runs/msg39-supervisor-b-remaining01/rvv256 and runs/msg39-supervisor-b-remaining01/rvv256-audit.

MSG-39 supervisor first pass RVV512: 1770/2833 actual fields proved and independently audited. Still partial; native semantic fields, complete interfaces/public chain/runtime and portable full gate remain pending. Evidence runs/msg39-supervisor-b-remaining01/rvv512 and runs/msg39-supervisor-b-remaining01/rvv512-audit.

MSG-40 已核对并存档监督者终态：RVV256 1775/2833、RVV512 1770/2833 实际字段及其独立原生类型/STANDARD审计均有效，新增3545个证明源码模块，未复制.vo。剩余分别1058/1063，仍含每路486个未选语义字段；不是整核闭合。见runs/msg40-archive-baseline01。run33被截断的RVV128首轮全部不计结论，也未从中存档任何字段；监督者的新RVV128目录只读，未重启。

MSG-40 fresh packed/return batch RVV256: 138/138 selected actual fields proved and independently native-type/STANDARD audited. Still partial. Evidence runs/msg40-packed-batch01/v256 and -audit.

MSG-40 fresh packed/return batch RVV512: 158/158 selected actual fields proved and independently native-type/STANDARD audited. Still partial. Evidence runs/msg40-packed-batch01/v512 and -audit.

MSG-40 arithmetic batch RVV256: 133/217 selected actual pure fields proved and independently native-type/STANDARD audited. Still partial. Evidence runs/msg40-arithmetic-batch01/v256 and -audit.

MSG-40 arithmetic batch RVV512: 140/224 selected actual pure fields proved and independently native-type/STANDARD audited. Still partial. Evidence runs/msg40-arithmetic-batch01/v512 and -audit.

MSG-40 input/output-open batch RVV256: 158/206 selected actual fields proved and independently native-type/STANDARD audited. Still partial. Evidence runs/msg40-input-batch01/v256 and -audit.

MSG-40 input/output-open batch RVV512: 166/214 selected actual fields proved and independently native-type/STANDARD audited. Still partial. Evidence runs/msg40-input-batch01/v512 and -audit.

MSG-40 checked-source archive msg40-archive-checked01: {'128': 0, '256': 2245, '512': 2234} actual fields /2833 each, with exact native type and STANDARD audit; incomplete profiles remain partial. Audit sources/logs and fresh proof sources copied, no compiled cache.

MSG-40 input repair RVV256: 48/48 actual fields newly proved and independently native-type/STANDARD audited; partial. Evidence runs/msg40-input-repair01/v256 and -audit.

MSG-40 input repair RVV512: 48/48 actual fields newly proved and independently native-type/STANDARD audited; partial. Evidence runs/msg40-input-repair01/v512 and -audit.

MSG-40 arithmetic repair RVV256: 58/82 actual fields newly proved and independently native-type/STANDARD audited; partial. Evidence runs/msg40-arithmetic-repair01/v256 and -audit.

MSG-40 arithmetic repair RVV512: 60/84 actual fields newly proved and independently native-type/STANDARD audited; partial. Evidence runs/msg40-arithmetic-repair01/v512 and -audit.

MSG-40 original clamp/output-close RVV256: 93/103 native fields newly proved and independently native-type/STANDARD audited under unchanged C017b/C018; partial. Evidence runs/msg40-clamp-batch01/v256 and -audit.

MSG-40 original clamp/output-close RVV512: 100/110 native fields newly proved and independently native-type/STANDARD audited under unchanged C017b/C018; partial. Evidence runs/msg40-clamp-batch01/v512 and -audit.

MSG-40 min repair RVV256: 21/21 actual fields newly proved and independently native-type/STANDARD audited; partial. Evidence runs/msg40-min-batch01/v256 and -audit.

MSG-40 min repair RVV512: 24/24 actual fields newly proved and independently native-type/STANDARD audited; partial. Evidence runs/msg40-min-batch01/v512 and -audit.

MSG-40 RVV128 separate originally unselected which/return fields: 396/396 proved and independently audited, runs/msg40-which128-01. No overlap with supervisor structural selection; supervisor directory read only. Partial.

MSG-40 checked-source archive msg40-archive-checked02: {'128': 0, '256': 2457, '512': 2442} actual fields /2833 each, with exact native type and STANDARD audit; incomplete profiles remain partial. Audit sources/logs and fresh proof sources copied, no compiled cache.

MSG-40 checked-source archive msg40-archive-checked03: {'128': 396, '256': 2478, '512': 2466} actual fields /2833 each, with exact native type and STANDARD audit; incomplete profiles remain partial. Audit sources/logs and fresh proof sources copied, no compiled cache.

MSG-40 checked-source archive msg40-archive-checked04: {'128': 400, '256': 2490, '512': 2478} actual fields /2833 each, with exact native type and STANDARD audit; incomplete profiles remain partial. Audit sources/logs and fresh proof sources copied, no compiled cache.

## MSG-40：已核验的生成义务阻塞（2026-11-21）

原版 A/Bopt 的 NaN-bit **不等价**仍是主结果。GEMM 条件版仍为 C-017b/C-018；未修改 C、spec、输入域、intrinsic 合同或原生字段签名；本轮没有运行 QCP。独立 `pkg-gemm` 保持 **UNSEALED/partial**，不得以字段样本或预检替代整核通过。已批准 `pkg/` 的 11733 个文件重新核验为 0 bad，ledger 仍为 `6c9c9a246531d5f34de471570432c5916c536621aba3d1f03f6a4954211bdfae`，见 `runs/msg40-approved-igemm-pins01/status.json`。

当前已归档并独立核对原生类型及 STANDARD 的实际字段：

| 配置 | 实际字段通过 | 总字段 | 仍待正向证明 |
|---|---:|---:|---:|
| A NEON | 883 | 883 | 0（完整 VC_Correct 已闭合） |
| B RVV128 | 400 | 2833 | 2433 |
| B RVV256 | 2490 | 2833 | 343 |
| B RVV512 | 2478 | 2833 | 355 |

RVV256/512 相比监督者首轮 1775/1770，分别新增 715/708 项已审计字段；两路所有 pure 字段已通过。余项分别为 72 entail + 257/269 resource + 14 which。128 的 400 项只覆盖原首轮未选字段（396 which/return + 4 entail），与监督者首轮选择集合无交集；监督者 `runs/msg39-supervisor-b128-01/` 仍只读，不把其活跃状态或被回收的旧 run 计入成功。原生目标的 969 模块精确运输及 raw-body 绑定未改。

主要复用已有 Gemm PackedHeap、OutputState、RvvVector/RvvOriginalVector、统一 intrinsic 库和已检查的通用算术/数组引理，补上按实际地址匹配的数组读开合、8 对齐读边界、指针界限、min 上下界实例化及原始 clamp 顺序的桥接。没有引用旧 IGEMM 实际 VC 常量替代 GEMM 证明。与重新编写功能模型和浮点语义相比，主体继续复用既有模型；新增工作集中在原生公式的实例化和资源规范化，未估造精确节省工时。

归档批次：`runs/msg40-archive-baseline01`、`runs/msg40-archive-checked01` 至 `checked04`。最终 RVV manifest SHA 为 `6cba11bab699e35f722a818c26ac72efa314d4bdbd5e9fd221d1ca89e3e6d859`。只归档审计绑定的源码和证据，不拷贝编译缓存。最后的 `msg40-resource256-11` 476 再次通过但已存在，故没有重复计数；494 外层 300 秒终止、177 资源匹配失败均保留，未宣称反驳。

### 需要监督者审定：12 个全称原生 which 公式不成立

`pkg-gemm/proof/gemm-generation-blocker/Countermodel.v` 已由 Coq 证明三路各 4 个原生字段的否定：`test_rvv_which_implies_wit_115`、`219`、`313`、`397`（MR=4/3/2/1）。`runs/msg40-countermodels-all01-audit/status.json` 的 **12/12** 独立审计通过；审计逐个重新检查为原始 `unit_goal` 字段的否定，STANDARD 全部通过。反驳绑定原 raw Goal/unit 哈希，单独保存在 `proof/gemm-generation-blocker/`，正向字段 credit 为 **0**。

这些字段仅保留 MR 等式，没有 `0<=vl` 等范围前提。取 N=nc=KC=0、vl=-1、空数组和空状态，源 `advance` 用 max 将前缀保持为 0，目标 `uniform(-1)` 则违反 row_state 的 `0<=done`。该实例反驳的是缺少上下文的全称生成公式；不属于公开 C 输入域，不是新的内核执行反例。增加 timeout、换 tactic 或引理都不能证明原命题；保留同一完整 VC_Correct 签名就必须先处理这些公式。

请审定生成层如何把实际 C 上下文已有的 vl 事实保留到 which 义务（策略/内部断言的上下文传递），然后授权相应原生目标重生成及重新绑定。不得新增公开域条件、删除原字段或把反驳当作通过。MSG-40 明确“不再运行 QCP”，所以本轮没有擅自实施生成修复。详细公式、源码、精确类型及假设审计在 `pkg-gemm/proof/gemm-generation-blocker/README.zh-CN.md`。另外 10 个 output-close which 当前缺少显式主循环 vl=8 事实，仍列为待诊断，**没有**以 tactic 失败宣称它们已被反驳。

完整 RVV 接口及其公共 wrapper/比较器/配对调用链因此不能闭合，不能封存或运行成功整包门禁。`check_gemm.py` 已增加这些反驳的归档身份/生成绑定检查，`runs/msg40-preflight-blocker01/status.json` 通过预检后仍 rc3、partial=true、formal_complete=false，显式报告 12 个已反驳字段。这不是因为证明数量多而停工，而是现有不可改的原生命题已被检查为假；需要先裁定生成目标修复。

### 本轮运行证据与重试

GEMM 实际工具生成的 copy 头文件由 harness 原样 include，并调用其真实函数体，没有重定义 helper。`runs/msg40-gemm-copy01/status.json`：rc0，22 QEMU 配置，551392 lane checks，逐字核对头文件哈希，使用钉住工具及 `-ffp-contract=off` 等前提。此结果只覆盖 copy 运行，不替代完整辅助函数/配对调用者门禁。冻结原版 GEMM 反例及原函数体 22 配置结果仍见上一轮 `runs/msg39-original01`。

所有失败和诊断 run 保留。输入地址、min、guard、clamp 均先对照实际公式再更换共同方法；未加战术级 timeout。资源重试分别保留完整返回码、外层限时和源 SHA；没有把超时当成不可证。各次 `coqc` 仍为 32 GiB、有限外层 timeout、jobs32。当前 worker 启动的短命令全部终态；没有留下需 scope 存活的后台工作。监督者自有 RVV128 首轮不由本 worker 启停。


## MSG-41：证明侧修复与小单元闭合；监督者完整重生成命令

已按 MSG-41 授权完成注解修复，采用方案 (a)：加强 16 个内层循环 Inv 中的 `0<=vl<=8`，8 个已有循环体 Assert 同步保留这些派生事实；在主循环 store which 中保留实际已有的 `vl=8`，在尾部进度 which 中保留范围，并在 store-close 后继续保留这些事实。全部改动经 `pkg-gemm/proof/rvv_functional.py` 的 `vl_context=True` 注解模式进入被证单元；`prepare_rvv_units.py --vl-context` 及 `check_gemm.py --vl-context` 是正式重建路径。没有手改 raw Goal，没有改 `.strategies` 或 VC_Correct 的生成方式。

冻结 impl、spec、intrinsic 合同及相关模型仍匹配原 ledger（297 项），三路修复前后 C token 和入口 With/Require/Ensure 注解逐字相同。`out_state`/`row_state` 的定义含义没有变。新单元及各自 SHA 保存在 `pkg-gemm/proof/candidates/gemm-vl-context/` 和 `proof/gemm-vl-context-generation-targets.json`；新生成器、准备器、门禁及实际 192 GiB wrapper 都已钉住。原版 NaN-bit **不等价**主结论、C-017b/C-018 保留，原 12 个反驳不删除，只对应修复前绑定的原生公式。

### 小单元结果（不是完整 GEMM 字段计数）

从完整候选单元的 398 个 which 注解中，逐项投影全部 30 个 store-close 和 8 个 progress which；每路 38 个函数、190 个实际原生字段。只将寄存器数组地址推广为逻辑参数 R，保留源注解 SHA 与原字段位置映射。小单元先用 Assert 从旧上下文 `vl==8` 或 `0<nc && vl==min(nc,8)` 建立范围，再调用修复后的 which；新增 Assert 的建立义务也已正向证明。

三路均为 **190/190**：包括全部 12 个原反驳位置的修复后 which，以及 10 个 output-close 疑点（每路）的对应字段。每路包含两个策略接口的完整原生 `VC_Correct` 编译通过，逐字段原生精确类型及 STANDARD 独立审计也通过，总计 570 项小单元字段。`runs/msg41-scope-replay02/status.json` 是终态：从空运行目录重生成三路小单元 QCP，要求 raw Goal 字节一致，冷编译通用 helper、原生 Goal、全部字段、完整接口及审计，全部通过，rc3、partial=true、formal_complete=false、positive_kernel_field_credits=0。

实际小单元 QCP 每路为 64 GiB、900 秒外层上限；全部 coqc 32 GiB、300 秒有限外层上限、jobs32。小单元源码、原生 Goal、正向证明、完整接口、逐字段审计及命令/日志已归档 `pkg-gemm/proof/diagnostics/msg41-vl-context/`。可搬移的源码重放入口是 `proof/replay_gemm_vl_context_scope.py`，接受同包模型的 checked models 目录；不会导入旧 GEMM/IGEMM 实际字段常量。

10 个 output-close 疑点均是主循环第二个 8 列块：49、53、57、61、163、167、171、267、271、361。闭合要求 `p+8<=max(p,p+vl)`；原 which 的 `0<=vl<=8` 不能推出该关系。实际主循环已有 vl=8，带入 which 后全部可证。这里没有把旧战术失败当成正式反驳。

重试保留：`scope-proofs01` 是证明文件缺少显式 ZArith 导入的编译错误；sample02 验证了正向 which；proofs03 与 repair04 通过选择原生析取的完整资源分支，合计证明全部字段。独立冷重放 replay01 有 Python 缩进错误、未启动 QCP/Coq，修复后 replay02 全通过。所有诊断/失败目录保留，没有手改生成目标或新增公理。

### 需要监督者：三路完整目标的 192 GiB QCP

`runs/msg41-vl-context-preflight-final01/status.json` 已通过新门禁的全部小单元证据/源哈希检查，并从冻结输入严格 lowering 后逐字重建三路新单元：rc3、attempt_finished=true、regeneration_executed=false、inherited_field_credits=0。`runs/msg41-supervisor-argv192-01/prepared-status.json` 单独确认真实 QCP argv 中为 `--as=206158430208`，而不是只改 memory 标签；该次 qcp_executed=false。worker **没有执行 192 GiB QCP**。

请在本 work 目录分别执行以下三条命令。每个 run 目录必须不存在；如已存在请换新编号。旧完整生成三路实际分别耗时 37873、37798、37510 秒（约 10.4–10.5 小时），因此按 MSG-41 和共同要求交监督者执行。单路 QCP 限时 43200 秒，外层命令限时 45000 秒；每路真实 prlimit 192 GiB。

```sh
/usr/bin/timeout --kill-after=60 45000 python3 pkg-gemm/proof/check_gemm.py --jobs 32 --vl-context --regenerate-vl-context --supervisor-long --vlen 128 --qcp-seconds 43200 --run-dir runs/msg41-supervisor-rvv128-vl-context01

/usr/bin/timeout --kill-after=60 45000 python3 pkg-gemm/proof/check_gemm.py --jobs 32 --vl-context --regenerate-vl-context --supervisor-long --vlen 256 --qcp-seconds 43200 --run-dir runs/msg41-supervisor-rvv256-vl-context01

/usr/bin/timeout --kill-after=60 45000 python3 pkg-gemm/proof/check_gemm.py --jobs 32 --vl-context --regenerate-vl-context --supervisor-long --vlen 512 --qcp-seconds 43200 --run-dir runs/msg41-supervisor-rvv512-vl-context01
```

命令和 pin 的结构化交接：`runs/msg41-supervisor-handoff01/status.json`（prepared=true、executed=false），可复制的命令在同目录 `commands.sh`。新目标 manifest SHA：`afa7afd98d4889838b8b89e49011c781800a4a55fb39bbd040b2f2847d157dda`。

正常完成原生生成仍返回 **rc3**，不表示整核完成；应检查各 run 的 `attempt_finished=true`、`regeneration_executed=true`，以及对应 `generation-<VLEN>.json` 的 qcp_rc=0、真实资源 argv、新 raw/unit SHA 和原生字段清单。门禁会拒绝真实 prlimit 不为 192 GiB 或 unit SHA 不匹配的生成结果。

完整新 raw 尚未产生，所以新完整目标的字段总数和通过数均不冒造。旧 R58 的 400/2490/2478 保持原代际存档；**不直接继承**到新目标。新 raw 返回后必须重新绑定和逐项正向证明/审计，新增循环 Inv/Assert VC 也必须正向证明，之后才处理完整 RVV 接口、公共 wrapper/比较器/配对调用链及整包门禁。当前 pkg-gemm 继续 UNSEALED/partial。本轮不另启或写入监督者 RVV128 首轮目录。

MSG-41 最终汇总：`runs/msg41-final01/status.json` 核验 903 个新目标 pin、597 个小单元归档 pin，三路各 190 项精确类型/STANDARD 查询，全部通过。`runs/msg41-approved-igemm-pins01/status.json` 再次核验已批准 pkg 的 11733 个文件为 0 bad，ledger 未变；旧 GEMM 正向 manifest 与 12 项反驳 manifest 也未变。所有 worker 短命令均已终态，没有留后台工作；三路 192 GiB 长命令 prepared=true、executed=false。

MSG-42 fresh vl-context RVV128: 2485/2485 selected new-target fields proved and independently native-type/STANDARD audited (no old result credits). Native total2833; partial. runs/msg42-reference-batch01/v128 and -audit.

MSG-42 fresh vl-context RVV256: 2485/2485 selected new-target fields proved and independently native-type/STANDARD audited (no old result credits). Native total2833; partial. runs/msg42-reference-batch01/v256 and -audit.

## MSG-42：新 vl-context 目标的重新证明（部分，不能视为整核完成）

已完整读取 MSG-42 与共同要求，并继续采用 wp-kernel-closure 的“实际原生公式—依赖—独立审计”流程。原始 NaN 位不等价仍是主结论；C-017b/C-018 与冻结可执行源码未改变。本轮没有运行 QCP，没有读取或写入监督者的 RVV512 run 内容。

### 新目标绑定与正向结果

监督者 RVV128/256 终态中的真实 192 GiB argv、qcp_rc=0、unit/raw SHA 和目标 manifest 均已核对。128 unit SHA 为 `70f6cc129a7334dab7eb9416a972dc69ab579941d0eada24af958c44eeb22e54`，raw 为 `10f77551c422f836aa875e9d5a674227fde2356b12eda176851258e9cb40de26`；256 unit SHA 为 `5814d00fac86b45d92a6c51f4653630adb99be1e678eeea4b2d17a951a56fc71`，raw 为 `855ef51b43a1b5eef9d97a189cc540b627c159bbd6e09d0a991b8a27dff68c5b`。每路 2833 个原生字段、5434 个定义。新公式运输的 632/632 个模块全部编译通过：定义体逐字重建，eq_refl 绑定，原始 VC_Correct 签名逐字保留。证据 `runs/msg42-transport01/status.json`。

| 新原生目标 | 正向重证且独立审计 | 未闭合 | 旧字段继承计数 |
|---|---:|---:|---:|
| RVV128 | 2509 / 2833 | 324 | 0 |
| RVV256 | 2509 / 2833 | 324 | 0 |
| RVV512 | 等待监督者结果 | 未建立新清单 | 0 |

每路由 sample 20、reference batch 2485、entry 4 个不重叠字段组成，全部重新 coqc，并独立按新的原始 unit_goal 字段类型与 STANDARD 假设白名单检查。要求重点复查的 ready 115/219/313/397 四处和 output-close 49/53/57/61/163/167/171/267/271/361 十处，在128/256两路均正向通过且审计通过。原先12个问题位置中属于512的4个，继续等待其新目标。每路剩68个 entail、256个 partial_solve；不能把已过字段拼成整核成功。

新的独立存档为 `pkg-gemm/proof/reuse-rvv-gemm/vl-context-192/manifest.json`，包含原生目标、运输绑定、模型/数学辅助源、fresh proof及其命令与审计证据。旧 R58 仅作 tactic 源参考，未导入旧实际字段证明常量。复用避免从零编写约2500个所选字段的 tactic，但没有省略新目标编译或审计。存档检查与异路径复制检查只验证身份和证据一致性，不宣称重新重放整个Coq包；结果在 `runs/msg42-archive-check02` 和 `runs/msg42-portable-archive-check02`。整个GEMM包仍 UNSEALED/partial，主门禁尚未形成新代完整闭包。

### 新发现：尾部入口注解的地址单位

128/256 原生 entail8/22/36/50（MR4/3/2/1）均保留了 `nc*(c_r-(BC0+r*SC0+4*(N0-nc)))==0`。c_r 是 float 指针，原生公式将右侧逻辑字节地址作为指针偏移再次乘 sizeof(FLOAT)。行0在已有游标等式代入后产生 `nc*(p+(-p)*4)=0`，而该位置的纯前提有 nc>0、p>0。

四个新无公理算术引理已编译并独立审计，证明上述局部算术冲突。**这不是完整析取型分离逻辑 VC 的形式反证，也不计入正向字段。** 精确完整原生定义、raw/unit绑定及未应用建议在 `pkg-gemm/proof/gemm-tail-cursor-annotation/`。这属于证明注解类型/单位问题，不是kernel数值反例。

`UNAPPLIED-integer-cursor.patch` 建议仅在该生成器表达式中把 c_r 转换为 uintptr_t，使减法在整数地址域解释；一行生成器对应10处注解，可执行C token和公开合同改动均为0。对冻结生成器的 fuzz=0 dry-run 通过。补丁没有应用；转换后的解析、转换范围义务和完整VC仍须重新生成验证，不能以当前算术引理替代。依据 MSG-42 禁止本轮 QCP 的要求，以及仍由监督者管理的512生成，冻结903文件没有改动。

### 公共组件进展

`pkg-gemm/proof/gemm-public-components-msg42/` 重新编译并审计通用比较器的26个原生字段与完整VC_Correct接口；compare_igemm函数名、函数体、合同和原始raw均保持原身份。精确C函数体在钉住gcc、`-ffp-contract=off -fno-fast-math -fno-strict-aliasing` 下通过9504例主机回归及输入保持检查。它比较数值/NaN类别，不是位级等价oracle，也不是GEMM kernel的ISA差分测试。

新增6个数学引理支持任意合法MR行与行跨度的两侧 output_done 打开、该行 values_agree 和关闭，已独立类型/白名单审计。另4个TailGuard引理仅为诊断。完整GEMM公共wrapper和配对C调用者尚未绑定当前原生目标，计数均为0。

### 重试与需要监督者

bias entail2 的语义迁移尝试三次未闭合，中间一次Abort探针只用于读取实际目标，均不计数。探针定位并修正了全局 rewrite 同时改写载入下标的问题，最终仍有未解决目标；按共同要求停止在该字段继续盲试。失败源与日志保留于 `runs/msg42-bias128-{01,03,04}`，不混入成功存档。

请监督者裁定尾部游标注解的整数地址修正，再安排后续三路完整生成（单次约9小时，按共同要求由监督者运行）。本轮不准备或执行绕过新目标身份检查的QCP命令。当前903个目标文件和原批准IGEMM包11733个pin均0 bad；原IGEMM ledger SHA仍为 `6c9c9a246531d5f34de471570432c5916c536621aba3d1f03f6a4954211bdfae`，见 `runs/msg42-frozen-check01.json`。本轮任务全部终态后再结束，不留worker后台任务。

MSG-42 存档检查重试：首版一致性检查器对每个字段重复解析约18 MiB的同一证据状态，命中250秒外层限时；这不是Coq证明失败。加入按路径缓存的只读JSON/SHA查询后，本路径与异路径各17246个存档pin及全部字段证据绑定检查均通过（check02）；证明源码、字段数与独立审计结论未变。首版运行已有限终止。最终汇总 `runs/msg42-final01/status.json`；worker本轮所有短任务均已终态，没有留后台任务。

## MSG-43：尾部游标单位修复已验证，完整生成交监督者

完整读取 MSG-43 与共同要求。监督者已确认这是注解错误并授权修复；按该授权实现了独立的 `pkg-gemm/proof/rvv_functional_cursor.py`。它调用原生成器，只改四个 outer Inv 中十处 `nc*(c_r-byte_address)==0` 为 `nc*((uintptr_t)c_r-byte_address)==0`。原 `rvv_functional.py`、MSG41 的903个文件、MSG42 的2509字段证明存档均未修改；原UNAPPLIED补丁保留为历史，新的授权修复使用独立生成器入口。三路逐字比较公开合同、比较全部C token，均相同。spec、合同、输入域、谓词含义/签名和可执行C均未变，C-017b/C-018及原始NaN位不等价主结论保持。

### 同类注解一次排查

`runs/msg43-unit-audit03/status.json` 逐条记录三路完整函数全部注解中的地址运算：每路267处裸指针等于逻辑Z字节地址，160处scalar store元素偏移、144处weight元素偏移，以及十处修复后的整数守卫。main/inner/tail 的 a_r、ak_r、w/w0/w1、c_r 等式右侧均是逻辑Z字节地址，不会再次缩放；`store(ak_r+j,...)` 的 j 为float元素，对应逻辑下标增加j；`(uintptr_t)(w_z+8/16/24)` 对应打包模型32/64/96字节。D是逻辑Z，`D-byte_address`已是整数减法。未发现需要额外修改的同类错误。注解扫描未更改源码。

### 小单元前端、正向证明与独立审计

保留实际C指针类型、完整main前件和outer后件、全部资源及尾部入口条件，构造MR4/3/2/1的直接转换小单元，逐一映射完整目标的entail8/22/36/50。`(uintptr_t)c_r`被QCP接受；原生公式为整数差，没有sizeof(FLOAT)的重复缩放。小单元每路恰有4个返回字段，无新增转换安全字段，不需要选择其他写法。

三路小单元 **各4/4正向通过**，完整VC_Correct接口（含exact/neon策略接口）通过，独立原生unit_goal类型与STANDARD假设检查通过。`runs/msg43-scope-replay03/status.json` 从空run目录重新运行小单元QCP，raw SHA逐字一致，再冷编译24个数学/战术依赖、3个原生goal、12个字段证明和3个完整接口，最后独立审计。QCP每个64GiB、900秒；coqc每个32GiB、300秒；jobs32。复用的模型目录源码逐项检查SHA，未声称重新编译整套模型。归档在 `pkg-gemm/proof/diagnostics/msg43-cursor-units/`，成功冷重放证据在相邻的 `msg43-cursor-units-replay/`。

这些只是精确注解转换的小单元证据，**新完整kernel字段计数为0**。完整新raw尚未生成，字段总数未知，不能把小单元字段或旧128/256各2509字段计入新目标。被监督者停止的 `msg41-supervisor-rvv512-vl-context01` 没有读取、写入或使用。

### 新目标、准备门禁与后续脚本

新目标清单 `pkg-gemm/proof/gemm-cursor-generation-targets.json`：1098个pin，SHA `3996c68e7f9d9694b35376da348df5de4aa8d421cf7c187932f27ea298a6ca5a`。三路新完整单元SHA为：

- 128：`969b2f116e117d22b723edae02ca1b73f8e4ac3456bd0c9efb0ffda830538949`
- 256：`118d008a51fe5a771cb45a3e6822764a497ff69c64664064047629e0f812fd11`
- 512：`fcf1751c039de25557656e86ec36442f505261eaf463a59e1dd9ff4b38fa5e29`

`runs/msg43-preflight-final02/status.json` 已通过：严格重做钉住的R58 lowering后，逐字重建三路新完整单元，C_tokens_unchanged=true；只准备、未执行完整QCP。`runs/msg43-portable-preflight-final01/` 把清单列出的依赖和ledger复制到异路径后，重新执行同一准备门禁并通过；并非完整kernel门禁成功。所有路径从脚本所在包推导，存档中的绝对路径仅为历史运行记录。

新的 `prepare_rvv_cursor_units.py` 沿用MSG41经过检查的准备代码，但选择新的注解生成器、目标清单和命名空间；真实prlimit按memory-gib产生。完整QCP执行强制要求supervisor-long与192GiB。`runs/msg43-supervisor-handoff01/status.json` 为三路逐一执行了**不启动QCP**的192GiB argv准备检查，均真实包含 `--as=206158430208` 与43200秒，qcp_executed=false；不是只改JSON标签。

后续脚本已整理：`import_gemm_cursor_generation.py` 拒绝非新目标/非终态/错误真实资源argv，并建立0继承计数的新bundle；`prepare_gemm_cursor_support.py` 按依赖冷编译24个数学/战术模块；`gemm_cursor_transport.py` 重新分块并以eq_refl绑定所有原生定义；`reprove_gemm_cursor.py` 从已钉住的MSG42存档取tactic源，按新原生类型重编译，禁止导入旧实际字段证明常量；`audit_gemm_cursor_fields.py` 再独立检查原始unit_goal类型及STANDARD。512仅有256的tactic参考，不能继承结论；未映射旧ID必须保留为待处理项。未来新完整raw路径尚待实际运行，本轮只验证了脚本语法和当前支持模块/小单元流程。具体顺序在 `proof/GEMM-CURSOR-REGEN.zh-CN.md`。bias entail2没有继续尝试。

### 需要监督者运行：三路完整192GiB生成

每路预计约9小时，超过2小时，按共同要求交监督者执行。以下命令从本work运行；各run目录必须不存在。worker本轮没有执行任何完整192GiB QCP。

```sh
/usr/bin/timeout --kill-after=60 45000 python3 pkg-gemm/proof/check_gemm_cursor.py --jobs 32 --regenerate --supervisor-long --vlen 128 --qcp-seconds 43200 --run-dir runs/msg43-supervisor-rvv128-cursor01

/usr/bin/timeout --kill-after=60 45000 python3 pkg-gemm/proof/check_gemm_cursor.py --jobs 32 --regenerate --supervisor-long --vlen 256 --qcp-seconds 43200 --run-dir runs/msg43-supervisor-rvv256-cursor01

/usr/bin/timeout --kill-after=60 45000 python3 pkg-gemm/proof/check_gemm_cursor.py --jobs 32 --regenerate --supervisor-long --vlen 512 --qcp-seconds 43200 --run-dir runs/msg43-supervisor-rvv512-cursor01
```

正常生成仍返回rc3，表示整核未完成。请检查attempt_finished=true、regeneration_executed=true、对应generation-VLEN.json的qcp_rc=0、新unit/raw SHA、原生字段清单，以及真实192GiB argv。三条命令也在 `runs/msg43-supervisor-handoff01/commands.txt`；其状态为prepared=true、executed=false。新目标返回后先导入和运输，再重新正向证明/审计；旧2509仅提供tactic参考。

### 重试与边界

首次证明脚本有Ltac空格语法问题；第二次的显式Assert会遗忘初始C参数快照，产生不适合该诊断合同的返回义务。读取真实原生目标后改为直接main→outer转换，未修改完整kernel候选的其他注解。初版冷重放漏带Geometry8依赖的WeightBounds；现完整24模块按依赖重放。最小异路径依赖复制先发现遗漏白名单，再发现R58工具四个policy文件；清单已补全，最终异路径准备通过。所有失败运行保留，未计字段。

整核依然partial/UNSEALED，公共wrapper/配对调用链和完整门禁尚未闭合。最终汇总写入 `runs/msg43-final01/status.json`；worker所有短任务终态后结束，不留后台任务。


## MSG-46

本轮交付独立候选 `pkg-gemm/proof/gemm-joins-msg46/`，**完整 QCP 未运行**。相对已批准 MSG-45/R58 基线，只新增48个 Assert、加强8个已有 Assert；24个 Inv、运行时全部 C token、函数 With/Require/Ensure、intrinsic 合同及输入域保持。原版 NaN 位不等价仍为主结果，C-017b/C-018 不变。新整核字段信用为0，整个 GEMM 仍 partial/UNSEALED。

已完整读取 MSG-46、共同说明、新服务器补充和 MSG-45；按定位读取 REPORT 的指定内容。现有 REPORT 没有 MSG-45 章节，另核对了 `dev/msg45/STATE.md`、最终候选与预检工件。仅追加本节，没有恢复或改写旧报告历史。

### 状态膨胀：当前 R58 与早期日志分开计数

重新流式分析已完成的 `runs/msg43-supervisor-rvv128-cursor01/b128-qcp/qcp.stdout`（885428098字节），绑定 unit `969b2f11…538949`，qcp_rc=0、实际墙钟41641.724秒。1742个打印后状态、17处路径数变化，详见 `runs/msg46-r58-inventory01/status.json`。下面 E/P/S 是**所有打印路径合计**的存在变量、顶层纯事实、空间项，包含 C 栈单元；不展开谓词内部量词，不是物理字节或耗时比例。行号只对应这个冻结 unit。

| MR | 位置 | 行 | 路径 | E | P | S |
|---:|---|---:|---:|---:|---:|---:|
| 4 | 主 nc 出口/重入 | 1880 | 1 | 106 | 383 | 59 |
| 4 | 主四步 k 体末 | 1762 | 1 | 85 | 230 | 99 |
| 4 | 主 k 余项末 | 1803 | 1 | 88 | 314 | 57 |
| 4 | 尾 vsetvl/偏置后、k 初始化 | 1900 | 2 | 68 | 360 | 74 |
| 4 | 尾四步 k 体末 | 1989 | 1 | 59 | 182 | 73 |
| 4 | 尾 k 余项末 | 2025 | 2 | 158 | 698 | 84 |
| 4 | 尾 nc 进度/重入 | 2066 | 2 | 180 | 722 | 90 |
| 3 | 主 nc 出口/重入 | 2328 | 1 | 86 | 346 | 50 |
| 3 | 主四步 k 体末 | 2235 | 1 | 68 | 201 | 82 |
| 3 | 主 k 余项末 | 2270 | 1 | 73 | 297 | 49 |
| 3 | 尾 vsetvl/偏置后、k 初始化 | 2345 | 2 | 58 | 354 | 66 |
| 3 | 尾四步 k 体末 | 2422 | 1 | 47 | 158 | 61 |
| 3 | 尾 k 余项末 | 2451 | 2 | 132 | 662 | 74 |
| 3 | 尾 nc 进度/重入 | 2483 | 2 | 148 | 678 | 78 |
| 2 | 主 nc 出口/重入 | 2690 | 1 | 66 | 309 | 41 |
| 2 | 主四步 k 体末 | 2621 | 1 | 51 | 172 | 65 |
| 2 | 主 k 余项末 | 2650 | 1 | 58 | 280 | 41 |
| 2 | 尾 vsetvl/偏置后、k 初始化 | 2704 | 2 | 48 | 348 | 58 |
| 2 | 尾四步 k 体末 | 2769 | 1 | 35 | 134 | 49 |
| 2 | 尾 k 余项末 | 2791 | 2 | 106 | 626 | 64 |
| 2 | 尾 nc 进度/重入 | 2814 | 2 | 116 | 634 | 66 |
| 1 | 主 nc 出口/重入 | 2966 | 1 | 46 | 272 | 32 |
| 1 | 主四步 k 体末 | 2921 | 1 | 34 | 143 | 48 |
| 1 | 主 k 余项末 | 2944 | 1 | 43 | 263 | 33 |
| 1 | 尾 vsetvl/偏置后、k 初始化 | 2977 | 2 | 38 | 344 | 50 |
| 1 | 尾四步 k 体末 | 3030 | 1 | 23 | 110 | 37 |
| 1 | 尾 k 余项末 | 3045 | 2 | 80 | 590 | 54 |
| 1 | 尾 nc 进度/重入 | 3059 | 2 | 84 | 590 | 54 |
| 全部 | switch 后最终 which | 3068 | 12 | 568 | 3090 | 228 |

代码的实际分区是 MR=4/3/2/1，以及 nc≥16、尾余数0、1–8、9–15。余数0跳过尾体；9–15先处理8列，再进入1–7列。不要把 MR 的 switch case 当成 nc 的16种 case。

当前 R58 每个 MR 都观察到 `1 → 2`（尾 `nc>8?8:nc`）→ `1`（已有四步体 Assert）→ `2`（未执行该体的路径/后续深度出口上下文）→ 下一 MR 的 `1`。函数出口则汇集四个 MR 的三种终态，共12路。独立分支理论上可按 m×2 继续复制整个历史；但现有 Inv/Assert 会重新归并，**不能把当前 R58 写成一直按2×2×2累乘**。

早期 MSG-26 的确有 `1→2→4→8`：首次尾 ternary×2，do重入附近再×2，再执行 ternary×2。原784/2888/296是8路合计，单路98/361/37；不是784个变量的一条路径。重新核对见 `runs/msg46-inventory02/status.json`。R58 已削减这部分，不能把既有收益记到本轮。当前仍重的部分是展开体里继续存活的 qcpv_t*/vb*/av*、标量余项的长历史、尾部两路上下文及最终12路汇集。

### 切点设计与精确历史

| 位置/数量 | 最终方案 | 保留内容与理由 |
|---|---|---|
| nc 主/尾块，8处 | **vsetvl之后** Assert | 原完整 outer Inv、入口身份、尾余数界，以及派生的实际 vl、0<vl≤8；在两条 ternary 路径产生后汇合 |
| 四步体已有入口，8处 | 加强原 Assert | 改为 guard加完整已加强 Inv；同步保留十个 @pre 身份关系及尾部 nc≤N0%16 |
| 四步展开阶段，24处 | 每个 MR 主/尾各在阶段1/2/3后 Assert | 初始累加器语义、全部活跃向量数组、全部已加载标量与 bits32 关系、每次官方 load/FMA 的精确结果与独立尾数组长度 |
| k 标量余项，8处 | body入口 Assert | 完整 Inv与真实 k>0；前一体的局部临时对象已正常离开 C 作用域 |
| k 出口，8处 | Assert k=0加完整 Inv | 精确累加语义、游标、入口快照、ro与out_state、仍存活的所有 vacc 数组；置于 clamp 临时量声明之前 |
| 尾 while(1) 重入 | 保留已批准 Inv，并使用上述 vsetvl后/深度切点 | 保留 nc≤N0%16 和模8关系，覆盖初始尾块及剩余尾块；不改 R58 控制流 |
| 最终12路 | 试验后**未纳入** | 抽象12终态的末端汇合原型使VC37→16，但时间1.8→11.1秒、峰值48.6→88.1MiB；没有测得时间/内存收益，不据此扩充候选 |

参照 c04 `development/25f/generate.py` 106–119行，枚举实际活跃资源，而非只写 vacc 的功能谓词。每次 copy 保留源、目标相同载荷；旧 qcpv_t* 和 vb* 在离开作用域前仍逐一列出。`History.v` 的24个**透明 Prop 定义**保存精确官方调用关系，隐藏的只是各次独立尾列表见证，不丢弃语义。没有新 intrinsic 合同或公理。生成器对未知调用/声明模式直接失败，不静默跳过。

原 MSG-45 Inv 的加强没有同步到旧8个 body Assert。注解往返小单元的原生后续前提，旧版没有十个 origin 关系及尾余数界，同步版全部保留；见 `runs/msg46-sync-preservation01.json`。这是上下文保留诊断，不是新的 C 反例或整核字段证明。

精确历史先经过真实 float 指针类型的新鲜 QCP 翻译，再逐项由 Coq 检查定义相等性：24/24通过；独立类型与 STANDARD 查询24/24通过，unexpected assumptions为空。证据分别在 `runs/msg46-history-equality02`、`runs/msg46-history-audit01`，并复制到候选 evidence/。初稿复合指针 cast参与减法时被 QCP 再缩放，已改为先转换指针基址、再显式加4×元素偏移；原生对应检查通过后才采用。**这些信用是历史编码检查，不是48个新 Assert 的完整内核建立/保持证明。**

### 单切点实测

全部使用 VLEN128、同一策略和 QCP；生产 C token严格不变，成对切片的 C token也逐一相同。每个具体切点单独一个单元：展开前缀从原 Inv到该点及下一条 C 语句，先前阶段不插新切点；其余为实际 nc前缀、标量体或退出后的 clamp 前缀。公共包装器用相同的向量参数适配、将入口快照表示为逻辑 origin，**仅比较生成成本，不给原生内核证明信用**。尤其不把按值向量参数新增的根单元当垃圾丢弃来声称证明通过。

每次 QCP 16或64GiB，单切点120/240秒；组合循环180/600/1500秒，均小于2小时。用 `os.wait4` 的单子进程 rusage记峰值、monotonic记墙钟，子进程设 RLIMIT_AS，不调用或安装 time。包内实际 runner的小单元还读回了有效64GiB软/硬上限，见 `runs/msg46-package-runner-scope02/status.json`。

下表均为**基线→候选**；RSS单位MiB，时间秒。†表示在240秒预算截尾，VC总数未知，不能把日志中的0当作“0个VC”。48个具体切点有45组成对完成，3组截尾；全部具体 argv、资源、SHA及原生字段清单在 `runs/msg46-results01.json`。

| MR | 单一切点 | 秒 | 峰值MiB | VC |
|---:|---|---|---|---|
| 4 | 主 k 退出 | 42.8 → 26.8 | 326.0 → 283.2 | 28 → 29 |
| 4 | 主 vsetvl 后 | 23.3 → 16.4 | 288.1 → 229.6 | 28 → 29 |
| 4 | 主 标量 k 入口 | 89.6 → 65.8 | 982.0 → 860.9 | 59 → 60 |
| 4 | 主 展开阶段 1 | 136.7 → 134.1 | 2125.9 → 2177.4 | 92 → 93 |
| 4 | 主 展开阶段 2 | 240.7† → 240.4† | 4261.6 → 3695.0 | 未知† → 未知† |
| 4 | 主 展开阶段 3 | 240.3† → 240.3† | 3798.9 → 3854.8 | 未知† → 未知† |
| 4 | 尾 k 退出 | 18.4 → 12.4 | 138.0 → 128.3 | 16 → 17 |
| 4 | 尾 vsetvl 后 | 19.5 → 11.6 | 241.1 → 137.6 | 30 → 21 |
| 4 | 尾 标量 k 入口 | 36.8 → 31.2 | 353.1 → 325.5 | 74 → 75 |
| 4 | 尾 展开阶段 1 | 48.8 → 60.5 | 637.4 → 671.0 | 63 → 64 |
| 4 | 尾 展开阶段 2 | 113.2 → 117.5 | 1578.0 → 1617.9 | 100 → 101 |
| 4 | 尾 展开阶段 3 | 213.0 → 217.8 | 3055.9 → 3091.9 | 137 → 138 |
| 3 | 主 k 退出 | 26.3 → 16.1 | 235.2 → 207.8 | 22 → 23 |
| 3 | 主 vsetvl 后 | 15.9 → 12.3 | 210.1 → 174.6 | 26 → 27 |
| 3 | 主 标量 k 入口 | 52.9 → 43.2 | 684.8 → 603.4 | 52 → 53 |
| 3 | 主 展开阶段 1 | 87.4 → 86.6 | 1475.7 → 1525.0 | 84 → 85 |
| 3 | 主 展开阶段 2 | 216.4 → 211.0 | 3964.3 → 4009.2 | 135 → 136 |
| 3 | 主 展开阶段 3 | 240.6† → 240.5† | 4565.5 → 4180.9 | 未知† → 未知† |
| 3 | 尾 k 退出 | 10.6 → 8.5 | 107.3 → 101.3 | 13 → 14 |
| 3 | 尾 vsetvl 后 | 13.6 → 9.1 | 177.6 → 113.6 | 28 → 20 |
| 3 | 尾 标量 k 入口 | 23.7 → 21.6 | 250.3 → 234.3 | 58 → 59 |
| 3 | 尾 展开阶段 1 | 35.1 → 38.6 | 446.1 → 478.8 | 58 → 59 |
| 3 | 尾 展开阶段 2 | 71.5 → 83.8 | 1061.2 → 1098.9 | 91 → 92 |
| 3 | 尾 展开阶段 3 | 131.4 → 123.3 | 2011.5 → 2052.7 | 124 → 125 |
| 2 | 主 k 退出 | 13.3 → 9.9 | 159.4 → 143.4 | 16 → 17 |
| 2 | 主 vsetvl 后 | 8.7 → 8.5 | 138.1 → 124.6 | 24 → 25 |
| 2 | 主 标量 k 入口 | 28.7 → 26.0 | 442.5 → 394.8 | 45 → 46 |
| 2 | 主 展开阶段 1 | 47.1 → 49.8 | 945.9 → 993.0 | 76 → 77 |
| 2 | 主 展开阶段 2 | 114.0 → 121.5 | 2432.2 → 2486.0 | 120 → 121 |
| 2 | 主 展开阶段 3 | 219.1 → 231.3 | 4795.8 → 4846.0 | 164 → 165 |
| 2 | 尾 k 退出 | 8.0 → 6.4 | 80.8 → 78.0 | 10 → 11 |
| 2 | 尾 vsetvl 后 | 8.7 → 6.9 | 120.6 → 91.6 | 26 → 19 |
| 2 | 尾 标量 k 入口 | 13.3 → 12.1 | 167.0 → 159.4 | 42 → 43 |
| 2 | 尾 展开阶段 1 | 18.8 → 22.8 | 296.7 → 325.4 | 53 → 54 |
| 2 | 尾 展开阶段 2 | 37.7 → 43.6 | 658.3 → 695.2 | 82 → 83 |
| 2 | 尾 展开阶段 3 | 67.5 → 68.0 | 1206.4 → 1249.2 | 111 → 112 |
| 1 | 主 k 退出 | 6.2 → 5.9 | 98.5 → 94.6 | 10 → 11 |
| 1 | 主 vsetvl 后 | 5.0 → 7.4 | 68.6 → 78.1 | 22 → 23 |
| 1 | 主 标量 k 入口 | 17.4 → 12.5 | 246.7 → 231.9 | 38 → 39 |
| 1 | 主 展开阶段 1 | 25.1 → 28.6 | 528.2 → 573.3 | 68 → 69 |
| 1 | 主 展开阶段 2 | 53.7 → 57.7 | 1242.0 → 1299.8 | 105 → 106 |
| 1 | 主 展开阶段 3 | 97.7 → 99.1 | 2344.2 → 2408.9 | 142 → 143 |
| 1 | 尾 k 退出 | 4.4 → 5.2 | 58.1 → 60.1 | 7 → 8 |
| 1 | 尾 vsetvl 后 | 4.7 → 5.3 | 68.1 → 71.6 | 24 → 18 |
| 1 | 尾 标量 k 入口 | 8.8 → 6.7 | 99.6 → 100.1 | 26 → 27 |
| 1 | 尾 展开阶段 1 | 11.9 → 16.2 | 182.1 → 207.6 | 48 → 49 |
| 1 | 尾 展开阶段 2 | 21.9 → 22.6 | 360.1 → 392.9 | 73 → 74 |
| 1 | 尾 展开阶段 3 | 35.2 → 32.5 | 616.6 → 658.5 | 98 → 99 |

独立前缀主要量化**建立切点的成本**，不把其轻微开销解释成整个后续程序更慢；真实后续收益另由下列完整循环比较。MR3主阶段3、MR4主阶段2/3在断言之前已有昂贵前缀，单独在末端插一刀不能避免这段成本，因此保留截尾结果。没有用提前终止后的较小RSS冒称完整工作量的峰值下降。

### 完整循环/组合测量

| 切片 | 秒 | 峰值MiB | VC |
|---|---|---|---|
| MR1 主四步完整 k 循环 | 188.7 → 89.0 | 3461.7 → 1533.5 | 155 → 158 |
| MR1 尾四步完整 k 循环 | 47.2 → 53.7 | 931.5 → 569.6 | 107 → 110 |
| MR4 主四步完整 k 循环 | 1134.2 → 479.8 | 18219.0 → 5590.1 | 242 → 245 |
| MR4 尾四步完整 k 循环 | 330.4 → 204.1 | 4615.9 → 1782.6 | 158 → 161 |
| MR1 主标量完整 k 循环 | 74.2 → 25.6 | 885.9 → 381.3 | 41 → 42 |
| MR1 尾标量完整 k 循环 | 43.8 → 21.0 | 377.6 → 192.0 | 29 → 30 |
| MR4 主标量完整 k 循环 | 180.3† → 139.5 | 1326.3 → 1066.7 | 未知† → 63 |
| MR4 尾标量完整 k 循环 | 180.2† → 49.2 | 1108.0 → 455.4 | 未知† → 78 |
| MR1 主标量循环加 clamp 前缀 | 109.7 → 85.9 | 1236.5 → 989.6 | 50 → 51 |
| MR1 尾标量循环加 clamp 前缀 | 73.1 → 54.6 | 526.8 → 433.3 | 35 → 36 |

MR4主四步循环为1134.2→479.8秒（2.36倍），17.79→5.46GiB；尾循环330.4→204.1秒，4.51→1.74GiB。MR1尾展开时间有轻微回退，内存仍下降；保留统一的精确历史切点以控制累积载荷。完整四步片段的基线与候选都已生成最终VC，区别是三处中间汇合；没有把48个新切点整核跑一次。该表的标量MR4基线两次截尾，不能计算精确加速比。

### 整核估计：算法与限制

**排程估计取约6–11小时、65–100GiB，中心时间约8.6小时；这不是新服务器上的整核实测或保证界。** 完整运行仍给监督者192GiB和24小时预算，并且一次只跑一个VLEN。

算法记录在 `runs/msg46-results01.json` 的 estimate：

1. 已完成的MR1/MR4主/尾展开，时间合计1700.49→826.62秒，比值0.4861；其峰值RSS之和比值0.3480。MR2/3只作线性插值，四个MR合计等于两个端点和的两倍。
2. 标量片段比值约0.4920；两个180秒基线是下界，故这个比值只作保守情景输入。源码四步/标量分别120/30次FMA，以0.8/0.2加权得 r=0.4873；这是源操作权重，**不是已测耗时占比**。
3. 以最近完成代128的 T0=41641.724秒为参照。若全部成本随r缩放，约5.64小时；只让一半成本缩放，约8.60小时。独立循环基线插值合计仅约1.21小时，远小于整核11.57小时，不能忽略其余残差；把残差完全保留、只减去已测片段节省量，约10.95小时。因此给6–11小时的情景范围，没有把日志字节当时间profile，也没有承诺2.36倍整核加速。MSG-45被停止/超时的运行没有新完整终态；旧服务器与新服务器绝对速度也未校准。
4. 内存基准125GiB取自任务给定120–130GiB中点。设不随局部优化缩放的保留比例a=0.25–0.65，使用 `125×(a+(1-a)×0.3480)`，得63.9–96.5GiB，取整65–100GiB。a是显式假设，不是测得的保留比例；IR/VC全局累积和分配器可能使实际值超出此区间，不能据此把完整运行压到64GiB。

### 证明侧影响

旧128/256各2825项包括398 which、345 safety、2002 partial、68已证 entail、12 return。新完整raw尚不存在，**直接继承的字段有效性为0**，每项都须按新原生类型重新编译与独立审计。

单切点观察：展开每处通常增加1字段；vsetvl后汇合同时消除分支重复，尾前缀的净变化为−6/−7/−8/−9，主前缀各+1。以24展开、8标量入口、8退出及上述nc净变化直接外推，点估计2847字段，保留约2750–2950的宽范围；初始化、出口和组合交互未知，**48条新Assert不等于恰好48个新字段**。

战术主体复用点估计约2405项：`398 which + 至多12 return + round(0.85×(345 safety+2002 partial))`；68个语义entail保守列入复审。对应约442项新写或明显调整，排程取350–600项；其中新汇合建立义务、8个原缺口以及历史展开/见证选择是重点。85%是明确的工程估计，不能在新目标生成前宣称已证明“2405项可复用”。本轮没有导入旧实际VC常量作新结论。

### 最终候选、预检与需要监督者

最终三路 C token及公开合同逐字核对通过，48个新Assert、8个加强Assert、24个原Inv不变，总注解832条。24个历史定义三种VLEN共用CAP参数。目标与准备依赖全部钉在 `proof/gemm-joins-msg46/targets.json`，SHA `090b11943a64d92165d8139c568b11da1777a82905913fd6c32d30ed8acf6ca0`。

| VLEN | 最终 unit SHA256 |
|---|---|
| 128 | `35ff5c8ba02d6c1ec096615b3b5ac8e7e6646b0ff1cd83704d0482991f84819f` |
| 256 | `ae019d914e6a20a174677c2771fbb87dba30efdd53efcdfe853911e42280aa14` |
| 512 | `58f2a2c96267d187023ecd3c60f9dfdccf16b62b29c43abe2c580a768161430d` |

`runs/msg46-final-preflights01.json`：三路从冻结输入严格重做已批准R58（12处）后重建，均rc3、prepared=true、qcp_executed=false；只复制钉住闭包到 `/tmp/c03-msg46-final-portable01/pkg-gemm` 后，128同样通过、unit相同。这是**准备搬移检查**，不是完整门禁或Coq冷重放。

旧准备器在新服务器会因旧系统工具SHA及缺失time拒绝。新prepare单独记录当前工具哈希与历史差异，保留历史ledger，严格核对原批准vendored R58源码、冻结C、旧lowered SHA和重建基线SHA；QCP/Coq二进制与旧pin相同。不下载安装time、不伪造time、不改变intrinsic库。本轮只在题目已冻结的v1.6.6闭包上改注解，没有夹带库迁移。开发实际QCP是单进程，入口--jobs8；旧准备子脚本的--jobs32仅为其只准备模式的兼容元数据，不启动32路证明。

已执行等价的prepare-only预检；监督者可先用新的空目录复核：

```sh
python3 pkg-gemm/proof/gemm-joins-msg46/prepare.py --vlen 128 --jobs 8 --prepare-only --run-dir runs/msg46-supervisor128-review01 --memory-gib 192 --seconds 86400
```

**下面只交接，没有执行。先跑VLEN128，不并行启动256/512：**

```sh
python3 pkg-gemm/proof/gemm-joins-msg46/prepare.py --vlen 128 --jobs 8 --execute --supervisor-long --run-dir runs/msg46-supervisor128-full01 --memory-gib 192 --seconds 86400
```

所有run-dir须不存在。实际runner在子进程setrlimit并读回软/硬上限，用Python记资源；检查 `generation/status.json` 的 qcp_rc=0、effective_child_rlimit_as、真实argv、峰值RSS、unit/raw SHA与全部字段。生成成功仍返回rc3，不代表内核闭合。新Goal需要先编译History.v并映射C03Msg46，再重建原生运输、正向证明、独立审计与完整接口；旧cursor importer不能跳过新目标身份检查。公共调用链/最终门禁不在本轮冒称完成。

### 完整性、失败与终态

`runs/msg46-frozen-check01.json` 核对批准IGEMM11733、MSG41目标903、MSG43目标1098、MSG42归档17246、MSG44入口1102、当前cursor归档20136及MSG45轮前13项，全部0 bad。旧包、原始C/spec/合同/策略、已封存raw及旧证明没有覆盖修改。MSG45准备闭包也由新目标的parent_files逐项核对。

失败记录保留且不计成功：往返探针最初把@pre写入首个Require，不在该作用域，后改成显式逻辑origin；单切片初稿误重命名了库前缀，sources01无效，sources02仅转换片段包装器；History初稿的混合指针减法在原生对应检查中失败，已修正并24/24通过；第一次严格prepare遇到新服务器旧工具pin差异；原型末端汇合未采用，其两次Coq导入/notation失败也没有证明信用。直接展开历史的180秒试稿与失配旧式指针表达式不计为有效性能收益。

全部工作已终态，不留后台任务。所有长整核命令executed=false；本轮没有触发需要改C、新公理或缩小spec的停止条件。汇总为 `runs/msg46-results01.json`、`runs/msg46-final-status.json`，均标 partial、formal_complete=false。下一步只由监督者运行上述128完整生成。

## MSG-47

本轮重新证明了 MSG-46 冻结整核目标。原版 NaN 位不等价仍为主结果；C-017b/C-018 条件结果沿用冻结 spec 的数值/NaN 类观察（有符号零按该观察处理），不宣称位级等价。三份监督者 raw goal 和 status 已冻结在 `runs/msg47-inputs01`，是本轮 RVV ledger 的唯一上游输入；监督者目录未改，旧 2825/2833 字段的 credit 未转移。

| VLEN | 新证明字段 / 原生总字段 | 独立类型及 STANDARD 审计 | 完整原生 VC_Correct |
|---|---:|---|---|
| 128 | 2515 / 2515 | 通过 | `runs/msg47-complete128-02` 通过 |
| 256 | 2515 / 2515 | 通过 | `runs/msg47-complete256-02` 通过 |
| 512 | 2515 / 2515 | 通过 | `runs/msg47-complete512-01` 通过 |

每路为 partial_solve 1702（pure737/resource965）、which_implies398、safety299、entail108、return8。每路全部5610个原生定义通过 literal-body / eq_refl 运输绑定；完整接口包含策略字段。NEON883/883在 `runs/msg47-cold-A02` 完成1767模块冷编译和独立审计。RVV128在 `runs/msg47-cold128-02` 完成2801模块冷编译及2515字段独立审计；256/512分别在 `runs/msg47-cold256-01`（695模块）和 `runs/msg47-cold512-01`（665模块）完成包内冷编译及每路2515字段独立审计，零失败。冷重放不使用包内既有vo作为输入。

STANDARD allowlist SHA256为 `c68d3f71f5161b757ad0074cf124238ea5ee5f69bfc86fa836cf46e6582eaedc`，18项既有公理，独立 Print Assumptions 对照通过，禁止公理 `addr_of_arrow_field_inv` 未出现。`runs/msg47-b1-final01` 三路B各检查4873个多行定义、82191个左端原子，重复地址均为0；另检查A和10份公开单元。B1仅扫描文本归一化的 points-to / UndefStructPred 地址，不展开数组和用户谓词。

公开组装层覆盖MR1–4：六个规范适配单元54字段、三个真实C比较调用者81字段，加上既有通用比较器26字段，共161字段、10个完整原生接口。`runs/msg47-public-cold01` 的200模块冷编译、161独立字段审计及10接口全部通过。`runs/msg47-public-native-bind01` 的10份小单元重新QCP生成与封存raw逐字一致；私有声明、公开spec声明、配对调用、结构体布局及28项身份/负向变异检查全部通过。新C单元是附加验证工件；原kernel C token、冻结注解、函数合同、intrinsic合同和spec均未修改，没有新增公理、弱化或整核QCP。

运行证据：

- `runs/msg47-nan-replay11-01`：固定QEMU11；NEON与RVV128/256/512 × O0/O2共8配置，7个冻结最小NaN见证的输出逐字匹配既有记录。
- `runs/msg47-runtime-helpers01`：22配置，每配置1033例，执行原kernel、新适配层、指针辅助及原比较器，检查C-017b样本、只读输入及输出边界。
- `runs/msg47-runtime-product03`：精确比较调用者/辅助/比较器C体通过18配置18594例；ABI代理检查每个实参，复用ISA worker的相同序列化输入及实际输出。代理不计作ISA内核执行。
- `runs/msg47-runtime-copy01`：include生成头并调用其中原copy体，无重定义；O0/O2及三种VLEN均通过。
- `runs/msg47-lowering02`：包内vendor规则工具重建、既有已签字NEON兼容补丁校验、A及三路MSG46 unit字节身份全部通过；没有重新生成整核目标。

历史完整 original 重跑 `runs/msg47-runtime-original01` 未通过：QEMU7 RVV128/O2返回-11，stderr为空，原因未定。该失败保留且不计通过；最终门禁采用上述QEMU11冻结最小见证及独立正向22配置。旧ledger的主机GCC摘要与新服务器不同；当前GCC只在MSG47的 `tool-pins.json` 单独钉住，旧批准ledger未改。

交付包为 `pkg-gemm/`，权威入口 `proof/check_gemm_msg47.py`，权威清单 `proof/msg47/package-ledger.json`（68522项，ledger本身除外）。工具及库均为包内普通文件，整体规则工具在 `tools-vendor/`，逐文件钉住sha。库沿用本轮MSG46冻结的v1.6.6；不在重新证明中迁移合同版本。入口按包路径解析资源，运行目录可外置。coqc单进程限32GiB，小公开单元QCP限64GiB；有进程外有限时间上限，不用tactic timeout和 `/usr/bin/time`。

门禁检查点：原包预检 `runs/msg47-package-preflight01` 与搬移包预检 `/tmp/c03-msg47-portable01/preflight01` 均按预期返回3（部分门禁，不是完整通过）。完整32任务门禁 `runs/msg47-package-full32-01` 已结束，rc=1：模型、A883、三路B各2515字段、公开层161字段/10接口、NaN最小见证均通过，但helpers的QEMU7 RVV128/O2返回-11，stderr为空；product和copy阶段因严格失败即停而未执行。该次运行最终状态保持 `formal_complete=false`。搬移包完整重放 `/tmp/c03-msg47-portable01/full32-01` 已结束，rc=0，3521.86秒；全部13阶段通过，`partial=false, passed=true, formal_complete=true`，包括22配置helpers、18配置18594例真实调用者及生成copy体。工作目录内留存状态、顶层日志和native运行记录于 `runs/msg47-portable-full32-archive01`。原路径失败没有被这一成功覆盖；本轮结果是“搬移完整门禁通过，原路径完整门禁有未解释的运行失败”，仍需监督者排查复跑差异。

复跑命令（必须使用新的空run目录）：

```sh
/usr/bin/timeout --kill-after=30s 7000 python3 pkg-gemm/proof/check_gemm_msg47.py --jobs 32 --run-dir runs/msg47-supervisor-full32-01 --execute
# 将完整pkg-gemm复制到另一目录后，从搬移包启动：
/usr/bin/timeout --kill-after=30s 7000 python3 /tmp/c03-msg47-portable01/pkg/proof/check_gemm_msg47.py --jobs 32 --run-dir /tmp/c03-msg47-portable01/supervisor-full32-01 --execute
```

批准的IGEMM及历史冻结工件最终保全检查见 `runs/msg47-preserved-check02.json`，均无摘要不符；IGEMM11733项、MSG41targets903项、MSG43targets1098项、MSG42archive17246项、MSG44entry1102项、oldcursor20136项及MSG45before13项。重试与审计细节、当前任务和接续点见 `dev/msg47/STATE.md`；批处理包装导入顺序及宽VLEN事实保留等修复只作用于新证明/包装工件，失败记录保留。

需要监督者：排查上述正常差分检查的运行失败，并裁定后续运行工具/前提；当前没有证据可以将其定性为kernel缺陷或模拟器缺陷。没有删除失败配置、缩小样本或更改冻结C/合同来取得通过。helpers失败输入SHA256 `669c19b42172be945c52739aa7aab22998e6f1304e3b489839353d76c6271050` 与先前通过的jobs8输入相同，生成C体逐字相同；但产物二进制不同（旧 `116e550e70cb1a698b37cd9731ad07eb6bca7515783d7940063df2301be056e9`，本次 `49d0a377f09c2b0544ec0d83459858b41676b0a05999e497d8fbc4b8e9d05d97`），两份runner差异仅生成C文件的绝对路径。不能据此忽略失败或声称原路径完整门禁通过。

最终收尾：`runs/msg47-package-final-pins01.json` 核验原包与搬移包各68522项，均无摘要不符，两份ledger SHA256同为 `3b8e9514318503a0bc576131c1a87530559d61a3665f7ba3ef43ffe349e9a402`。全部启动的编译、审计和门禁任务已退出；没有后台任务。最终未修改交付包来规避原路径运行失败。
