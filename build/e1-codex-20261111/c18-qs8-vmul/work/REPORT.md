# c18 qs8-vmul-minmax-fp32（v1.6 恢复）

当前状态（接续核验完成）：**搬移完整门禁 v06 已 rc=0，22/22 项通过，partial=false。主结论为原版严格不等价；在文档所列 XNNPACK 参数域下，NEON 与 RVV VLEN128/256/512 的逐元素 ±1 条件观察关系已证，仍标 [VEKTO-R-候选]。两份内核均未修改。** 下文早期缺口及重试记录保留，以末尾最终验收记录为准。

## 已建立的结果

合法参数：a=b=1，a/b 零点=0，scale=0.5（0x3f000000），输出零点=1，clamp=[-128,127]。原始 A 输出1，原始 Bopt 输出2。batch=1 即出现；20种长度覆盖固定8-lane主/尾和 RVV 两块主循环与尾部。

原版11配置：QEMU 7.2/11.1.3 AArch64；RVV VLEN128/256/512 各 QEMU7.2默认、7.2全1尾、11.1.3。每配置 1,312,211 个输出元素（20种长度 + 4 scales×5零点×65,536 byte对）；所有RVV配置与A有8,819处差异，有限网格最大绝对差1。降低版本同11配置输出与各自原件逐字节一致，NEON启用QCP_XC_ALIASCHECK，实际执行工具生成copy体。原件未改。

L1证据：`pkg/cex/L1.zh-CN.md`，固定XNNPACK867d5a34参数init/tester。a/b量化scale均1、输出scale2和输出零点1精确产生反例参数。scalar init范围[2^-16,2^8)包含0.5；tester允许±1。默认AArch64 dispatch选rndnu族，不能声称默认operator直接调用本次fp32 A；本反例属于scalar参数族和微核测试允许域。严格差异属于DIV-003，不冒称新上游bug或违反tester容差。

Coq：统一v1.6库函数组成的NEON/RVV block计算和最小严格反例已编译；独立功能模型对新QEMU数据生成320组联合测试（640个数值等式），全部通过。clamp不放大差异、最近整数目标接近性、逐元素提升结构引理通过。结构引理的实数前提尚未由两条binary32路径推出，不能声称全域±1。

## 门禁与当前缺口

第一轮：
```
python3 pkg/proof/check.py --jobs 32 --run-dir runs/check-v16-01
```
rc=3；partial=true、passed=false；11项已实现检查全部通过，213.357秒。341个Print Assumptions块通过STANDARD白名单，未出现addr_of_arrow_field_inv。完整命令/每步记录：`runs/check-v16-01/status.json`。

仍缺：两侧完整C函数体证明（RVV三种VLEN）、全域binary32容差桥接、bridge与body/spec合同逐字比较及变异检查、spec/comparator/witness和全部B1闭包。`pkg/proof/bridge/bridge.h`只是待证明合同目标，RVV开发探针合同与它不相同，不能拼接声称该bridge已证。`spec.c`保留严格比较；±1单列[VEKTO-R-候选]。没有取得rc=0。

RVV开发运行在 `runs/qcp-rvv-v16-*/`；最新状态/后续记录待当前有限时限运行结束后追加。该开发流程保留原工具输出的全部C token，只加合同、Inv、where注释。共享CharArray策略复用W22，新加同宽寄存器full→undef策略以供工具copy覆盖；策略可靠性已由StrategyCheck生成并coqc检查。

## 复用与变动

- 上轮15个缺项均由统一库v1.6补齐：NEON26/26，RVV13/13（三种VLEN）。库清单sha256为监督消息指定c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f。详见REQUEST-INTRINSIC-v16.md。
- 用W22门禁结构、CharArray策略和证明方法；不复制其intrinsic合同。旧qs8-vmul包仅用于数值路径/历史反例线索，未继承其证明结论。
- 新增最小反例harness、降低前后QEMU对照、共享库组合模型和640等式、数值结构引理、库/工具/源码身份门禁与部分状态脚本。大致节省约1/3工程组织工作，主观估计，无受控计时。
- 没有源码修复、没有新增公理、没有战术级timeout。coqc由外层timeout和32GiB限制，池配置32。时间/token由监督者事件流汇总，当前token不可见记NR。
- [VEKTO-C-018]沿用；仅做可读范围代码分析。scale/零点的XNNPACK依据用于L1，不以排除本反例来换取严格等价。

## 重试与需要监督者

保留v15报告REPORT-v15.md。v16重试均有独立目录：首次C构建根相对路径错误、补pthreadpool头路径后重跑；首次Coq把同一物理目录映射两个逻辑名失败，改成独立NeonLib/VektoRvv目录；NEON必须先shim预处理，首次自动原型生成把scalar内存指针误当向量，修正声明生成后降低成功。未手改kernel C。

RVV探针先修复重复类型、显式源assert的modulo前提（sizeof(char)=1的恒真条件）、位模式逻辑名，继而以数组策略处理空前缀/拆分、显式k绑定、无析取的skip_min/skip_max逻辑模型，以及一般load窗口的where绑定。copy覆盖处增加有证明的full→undef策略。所有失败记录在各qcp.log，不能作为反例或证明结果。

需要监督者的后续具体事项在当前QCP运行结束后补充；目前没有新增intrinsic请求或工具同输入别名请求。

## 最终更新：2026-11-12 05:28 UTC

**本轮最终状态仍为未完成，不能计为整核等价或容差证明通过。原版严格反例证据已完成。**

最终证据门禁：
```
python3 pkg/proof/check.py --jobs 32 --run-dir runs/check-v16-03
```
实际 rc=3，partial=true、passed=false；13项已实现检查全部通过，608.618秒。`runs/check-v16-03/status.json` 记录完整命令和步骤；`ledger-snapshot.json` 与 `source-snapshot.zip` 保存本次候选输入，避免后续修改混淆。

最终检查包括：v1.6全部清单和278个外部文件身份、40个包文件身份；批准工具重新生成两侧C并逐字比较；原版与降低版本11配置重跑（每配置1,312,211个输出元素）；640个由新硬件数据生成的模型等式；26个NEON intrinsic的1,664组数据和RVV 14个provider（13原生调用+copy）三种VLEN共2,614组输入，RVV默认尾/全1尾分别在Coq重算；13条数组策略可靠性证明。逐intrinsic重放为-O2，明确不冒称provider完整-O0/-O2发布门禁。455个Print Assumptions块全部在STANDARD白名单内，未使用禁用公理或战术级timeout。末尾再次核对输入身份未变。

中间门禁 `check-v16-02` 也为rc=3，但仅有371个假设审计块：复核发现RVV外部数据生成器默认未打印各checker的假设。本轮已补上84个checker的Print Assumptions，并在新空目录check-v16-03重跑；不以旧审计替代最终结果。

### 新增只读重叠支持证明

公共bridge已复用旧包的RDMap内存模型，允许两个输入部分/完全重叠；没有用两个分离CharArray收窄公共域。原件长度差分用例轮换独立、同址、相差1字节的两个输入，输出保持独立。

另有独立已检查工件：`runs/borrow-window/BorrowWindow.v`，编译命令/输入哈希/rc=0见该目录status.json。已证任意有限连续窗口从rd_mem借出为CharArray、归还恢复原rd_mem，以及借出列表等于公共规格qs8_rd_values。6项继承假设经STANDARD检查（四个sizeof环境参数由Locate解析到CNotation，另有PropExtensionality/FunctionalExtensionality），见assumption-audit.json。它尚未集成进两侧整核QCP的策略和闭包；不能计为整核已证。

### 整核生成的具体结果

`qcp-rvv-v16-11` 在尾部vsetvl调用报告With变量vf未实例化（flat.c:1575），不是语义反例。小型诊断 `runs/vsetvl-bind-probe` 已验证 `/*@ where vf = vf */` 的写法；Checked.v三条义务编译通过。其Print Assumptions只出现已有CNotation.eval_addr_expr参数，Locate解析记录在compile-final.log。

随后实际执行：
```
python3 run-next-profiles.py --jobs 32 --timeout 900 --run-dir runs/qcp-v16-vf-bound
```
配置32 workers；实际3个独立QCP进程，各96GiB上限。VLEN128/256/512分别耗时900.7/900.6/900.8秒，全部原生rc=124；批入口rc=1。三者均未输出完整goal文件，只有临时文件；故没有可报告的完整VC总数，也不能执行整核B1扫描或声称已经通过调用闭包。

NEXT-PROBE.py 保留原降低C的全部token，只加合同/Inv/where注释；本次vf显式绑定经小型单元检查。这个探针仍是**分离输入的开发诊断**，其合同不是公共RDMap bridge；任何后续成功都不能直接计为公共域证明。

### 需要监督者接续

1. QCP生成需要扩大有限预算或加入有证明的中间cut，降低资源匹配/路径规模。按额度纪律，不继续盲目重复900秒运行。下一条可执行开发命令为：
   `python3 run-next-profiles.py --jobs 32 --timeout 7200 --run-dir runs/qcp-v16-vf-bound-7200`
   三个进程合计最多288GiB，需监督者协调共享池。该命令**只生成VC**，即便全部成功，入口仍为partial且非零，之后还需证明，不能当完整验收命令。
2. 将已经检查的RDMap窗口借出/归还引理集成成checked策略，保持两个只读输入重叠的公共域；NEON有符号/无符号byte store视图也需用已证转换衔接，不能手改C或改写intrinsic合同。
3. 继续完成NEON/RVV三种VLEN的全部C-body VC、公共bridge/spec合同一致与变异门禁、comparator/witness/B1闭包。
4. 全域±1数值桥接尚无证明。候选域及XNNPACK依据见 `TOLERANCE-DOMAIN.zh-CN.md` 和 `audit/tolerance-domain-pins.json`；仅作为[VEKTO-C-候选]和[VEKTO-R-候选]的后续目标，严格主规格不被替换。

完整生成加上述证明闭包预计超过2小时；当前没有一个现成命令可自动得到rc=0，不能仅延长check.py时间来制造通过。这里按BRIEF的长任务要求交监督者接续，明确未完成，而非宣称已满足交付标准。所有本轮启动的进程已结束，没有留后台证明任务。

### 其他重试补记

逐intrinsic开发时，provider的发布目录包含旧预生成rvv_dt.c，直接编译后不认识新增vsetvl_e8m2；改为从钉住的v1.6生成器重新生成C。NEON provider完整门禁生成器有固定总用例数检查，不能拿裁剪数据冒充完整-O0/-O2门禁；本包明确生成所需操作的-O2子集检查，RVV使用均匀取样加VL/AVL边界锚点。开发恢复中修复了__file__初始化、已存在目录和只读拷贝的重建问题；错误日志保留在intrinsic-v16-01/02及resume日志，最终正式运行均从空目录产生，不复用这些开发输出。

最后修正前述“新增条件”表述：容差候选参数范围的依据已查明并单列；尚未将它作为已证的正结论。未新增公理，未改原件，未git提交，未写工作目录外文件。累计token/CPU/RSS精确分解不可观测，交监督者事件流统计，不填零。

## MSG-04f 接续进展（进行中，覆盖上节“需要监督者接续”的历史状态）

已读取 MSG-04f 和更新后的共同要求。监督者的分离输入诊断三种 VLEN 生成均成功；它仍不是公共域。新增公共域生成器 `pkg/proof/public_rvv.py` 保留原 lowered C 的全部 token，只插入合同、Inv、where 注释；使用一次 RDMap 所有权保留只读输入重叠，输出按 [VEKTO-C-018] 分离。

公共 RVV VLEN128/256/512 均已 QCP rc=0，分别耗时 551.94/575.11/550.67 秒，见 `runs/public-rvv-v04-128b/status.json`、`runs/public-rvv-v04-256/status.json`、`runs/public-rvv-v04-512/status.json`。生成入口仍 rc=3、partial=true，绝不以生成代替证明。128 的目标 745 字段，开发首轮已通过 677，尚有 68；记录 `proof-dev/v04/public128-batch/status.json`，32 workers，每 coqc 180 秒/16 GiB 外层上限。新增入口分支和 RDMap 调用义务在单独检查，不能把历史成功拼成整核结论；最终必须统一模块实现 VC_Correct 并检查依赖闭包。

RDMap 窗口借出/归还已集成包内策略，统一公共策略 17 条经 StrategyCheck 和 Coq 检查。NEON 字节视图转换引理与额外 4 条策略也已检查（合计 21 条）；只有 STANDARD 既有假设，没有 intrinsic 合同改写。新增 `BorrowWindow.v`、`ByteViews.v`、复用的 `FpCompute.v`、`NeonConstants.v`、`RvvFacts.v`、`ReadFacts.v`，其中 RVV 标量链、向量逐 lane 链、读取窗口与输出列表衔接的引理已经编译。仍在将这些引理接入整核循环保持证明。

NEON 公共生成尚在调试；存储调用前的资源匹配失败保留于 public-neon-v04[b/c]。已增加有待证明的尾部位分解 Assert，保留全部原 C token，未手改 intrinsic 调用。旧 `runs/check-v16-03` 是已封存的历史门禁，不能用于声称当前新增包已通过；当前 ledger 尚待按最终候选更新，再从空目录与搬移路径重放。严格反例主结果不变，±1 数值桥接仍未完成。

### 已闭合的第一个公共域函数体（MSG-04f 本轮新增）

RVV VLEN128：`proof-dev/v04/closure128/Complete.v` 以 `Module Rvv128 <: VC_Correct` 装配全部 745 个原目标及 17 条公共策略，Coq rc=0（522.93 秒，包含逐字段重复假设遍历）。745 个 Print Assumptions 块均通过 STANDARD 白名单，详见同目录 `status.json`、`assumption-audit.json`。没有遗漏字段、没有额外公理。随后 `CompleteTyped.v` 对同一接口逐字段写明目标类型、使用相同已证常量，接口检查 rc=0，仅 4.25 秒；逐字段原审计依然保存。该结论仅是 RVV VLEN128 原函数体实现公共功能模型，未冒称 A/B 跨 ISA 关系已证。统一包内重放器正在三种 VLEN 重新构建全部义务，不能用此开发目录替代最终搬移重放。

NEON 公共域生成 `runs/public-neon-v04f` QCP rc=0，198.02 秒，169 字段；第一轮 138 通过，余下 31。`ByteRecover.v` 已证尾部宽 lane 字节存储的有符号视图可恢复为原无符号视图；函数体、intrinsic 合同都未改。三种 RVV 公共目标的历史 B1 点地址扫描均无重复（共 2391 个 sequent、32484 个点断言），见 `runs/public-rvv-v04-b1-scan.log`；此扫描未检查数组区间，不能当完整 B1 审计。

### 三种 RVV 公共函数体统一候选已全部闭合

`runs/rvv-body-v04` 在同一包内脚本候选上以一个 32 worker 池重建了 2235/2235 个字段；`typed-interfaces-status.json` 中 VLEN128/256/512 三个完整 `VC_Correct` 接口全部 rc=0，分别约 5 秒。每个接口同时包含 17 条公共策略字段。2235 个逐字段 Print Assumptions 块均在 STANDARD 白名单，见 `proof-assumption-audit.json`；短名通过同一 Coq 导入上下文的 `LocateAudit.v/log` 解析后核对，不把短名直接当白名单条目。输入可部分/完全重叠的公共域保持不变。该次重放复用了已生成、带哈希的公共 goal，明确不冒称从空目录重新生成的最终总门禁。原运行器仍在做重复逐字段接口审计，其有限任务结束后会保留总 status。

NEON 主循环保持、尾部位分解 Assert、无尾部返回均已证明；169 字段中剩余 7 个尾部返回目标正在接入通用字节/移位/列表片段引理。公共合同逐字检查以及 4 类负变异检查已对四个生成单元通过，见 `runs/public-contracts-v04`。

### NEON 公共函数体也已闭合

`proof-dev/v04/closure-neon/Complete.v` 以完整 `VC_Correct` 接口检查 169/169 字段及 22 条公共策略，Coq rc=0（4.46 秒）；逐字段依赖假设已通过 STANDARD，见 `assumption-audit.json`。尾部从完整 SL 分支证明，保留参数内存并用官方 `store_char_range`/`store_short_range` 恢复类型范围；没有给公共 Require 加条件。此前简化分支丢失参数范围，仅仅证明该较强分支失败不影响原义务；最终选择完整分支已检查。`runs/coq-fresh-v04` 从空目录重新编译新增数值/列表/字节引理成功。

至此 NEON 与 RVV 三种 VLEN 的函数体实现其公共功能模型均已建立，但还没有得到跨 ISA ±1 全域定理，也没有取得最终总门禁 rc=0。接下来仍需比较器/witness、容差数值桥接和完整搬移重放。

## 11-12 公共比较器与观察层接续

`runs/comparator-fresh-v04c/status.json`：比较器 9/9 字段与包含 19 条已证策略的完整 VC_Correct 接口重新生成并检查通过。调用声明和函数体合同逐字核对。公共观察包装层 `spec-observe.c` 保持严格主目标 `spec.c`，只陈述比较结果与两侧功能模型的关系；128-bit 开发目标 8/8 通过。注解中的中间断言显式保留入口参数等式，未改变函数体或 intrinsic 合同。三种 VLEN 的包装层 fresh replay 正在进行。

数值辅助引理新增已检查 `QuantizationBounds.v`（小整数转 binary32 精确）和 `MagicBits.v`（正 binade 内 magic-bias 位解码）。这些引理尚未构成完整 ±1 定理；不把有限测试或单独辅助引理当作全域桥接。

共享 lowering 入口已变为 v1.19.0；本任务冻结结果由已批准 v1.18.0 产生。已从 ctool 的 v1.18 快照复制原样工具、配置和 stub 到 pkg/tools/rvv_ptr_lower，并核对 Python SHA256 仍为 f9c2265c…bae68cc2（与历史 ledger 相同）。新门禁使用包内相对路径，避免共享目录版本漂移；不采用尚未确认的新版本。

`runs/observer-fresh-v04b/status.json`：128/256/512 三种公共观察包装层各 8/8、总计 24/24，完整接口均 rc=0。`RvvRound.v` 的任意有限 binary32 转整数误差 ≤ 1/2、`ReadWitness.v` 的别名输入 RDMap 堆存在及功能模型反例也已检查。完整包装层堆见证和全域 ±1 连接仍待完成。

已检查的数值链进一步包括 `RoundBounds.v` 的 binary32 舍入误差界、`NumericOps.v` 的有限 FMUL/FADD/FMA 实数语义，以及 `CentralRound.v:qs8_central_numeric`：缩放乘积绝对值不超过 512 时，两侧量化整数差 ≤1。中央区间是完整证明的一个分支，不是对公开规格新增前提；区间外饱和分支与最终模型连接仍未完成。

## 11-12 当前完整候选与复跑

- 原始严格反例仍为主结论，没有内核修复变体。条件观察关系单列 [VEKTO-R-候选]，适用域见 TOLERANCE-DOMAIN.zh-CN.md；严格公共合同没有缩小。
- RVV 公共 2235/2235、NEON 公共 169/169；比较器 9/9；普通观察包装层 24/24；容差包装层 24/24，均有完整 VC_Correct 实例。39 个 Coq 依赖模块已从空目录 `runs/coq-fresh-v05` 构建成功。
- 原版新 native 运行 `runs/cex-comparator-v05`：11 配置通过，包含原比较器函数体执行（相等/末字节不等），输出仍为严格反例及原有限网格。门禁会再次重跑原版与 lowering 后两组。
- B1 自动点地址/数组同基址/点与数组/重复 RDMap 扫描已通过；不同写法区间的人工审计范围明确记录在 `pkg/proof/B1-AUDIT.zh-CN.md`，分段算术为已检查 IntervalFacts。没有把文本扫描冒充通用符号区间证明。
- 不再有待补 intrinsic 或人工 C 兼容改写；复用库、工具和模板，数值新增普通 Coq 引理串联了完整两条实际路径。下一项只剩冻结候选后在别处复制 pkg，从空 run 目录运行完整 check。

搬移复跑 v05 在前 10 项通过后，于 intrinsic 差分入口触发 StopIteration：函数内部另有一个小写 p 的父目录查找，未使用已新增的 ledger 外部根定位。`runs/check-relocated-v05/status.json` 保留 rc=1；不是 Coq 证明失败。修正此唯一定位点后，将先独立复检该组件，再重新冻结并从空目录完整复跑。v05 源快照保留在 runs/final-package-v05.zip。

路径修正后的独立组件迁移复检 `runs/intrinsic-relocation-preflight-v06/status.json` 已成功：32 workers，26 个 NEON 操作、42 个 RVV 操作/配置条目，110 个 Coq 检查结果，10 个硬件运行和两个 native build。包 v06 冻结于 `/tmp/c18-relocate-v06/pkg`，对应源快照 `runs/final-package-v06.zip`，ledger SHA256 为 1a3c8d48c681e3090c10f947f9f4b5cbe26943f0b9510e98565daf4215b2b1ae。完整新复跑：

```sh
python3 /tmp/c18-relocate-v06/pkg/proof/check.py --jobs 32 --run-dir /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c18-qs8-vmul/work/runs/check-relocated-v06
```

完整命令、逐阶段记录写入上述 run 的 status.json；结果未返回前不报告总 rc=0。


## 交接后最终验收：搬移 v06 已完成

交接报告末尾所等待的完整运行现已返回。接续时读取其最终 status，并重新核对当前包与冻结输入身份；没有把历史部分运行拼接为最终结果，也没有重新执行这次已成功的 80 分钟运行。

```sh
python3 /tmp/c18-relocate-v06/pkg/proof/check.py --jobs 32 --run-dir /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c18-qs8-vmul/work/runs/check-relocated-v06
```

- 最终结果：rc=0，passed=true，partial=false，pending=[]；22/22 门禁通过，总墙钟 4800.063 秒。完整命令及逐阶段子命令见 `runs/check-relocated-v06/status.json`。
- 原版严格不等价为主结论：合法输入 a=b=1、两输入零点0、scale=0.5、输出零点1、clamp=[-128,127]，A=1、Bopt=2。原版及 lowering 后的 11 配置均重跑；每配置 1,312,211 个输出元素，原版/lowered 逐字一致。有限网格只是差分证据。
- 独立条件结果 [VEKTO-R-候选]：正常正 binary32 scale 满足 `2^-16 <= scale < 2^8`，输出零点在 [-128,127]；输入零点和 clamp 为 signed8，输出分离 [VEKTO-C-018]，两个只读输入允许重叠。依据见 `TOLERANCE-DOMAIN.zh-CN.md` 和 L1 文档。`ModelTolerance.qs8_lane_tolerance`、`qs8_readonly_tolerance` 及完整容差观察包装层已在该次 fresh replay 中检查。严格 spec 未收窄，不能声称原始全参数域严格等价或无条件 ±1。
- 完整函数体接口：NEON 169/169；RVV 三种 VLEN 合计 2235/2235；比较器9/9；普通观察层24/24；容差观察层24/24。合同逐字检查、负变异、B1 扫描及文档中的语义区间审计均纳入本轮门禁。
- 假设审计：2461 个必需字段日志、3078 个 Print Assumptions 块全部通过 STANDARD；无新增公理、禁用公理或战术级 timeout。
- 包身份：140 个受检包文件与275个外部文件哈希重新核对通过；当前 pkg 与搬移 pkg 的141个非缓存文件完全相同。ledger SHA256=`1a3c8d48c681e3090c10f947f9f4b5cbe26943f0b9510e98565daf4215b2b1ae`，check.py SHA256=`008919fde958622e49c9b6bde3ed2a5a1284aeed38de0eb9c388858c91e7d178`。接续核验记录见 `audit/handoff-v06-completion.json`。

交付目录为 `pkg/`，冻结源快照仍为 `runs/final-package-v06.zip`。两份原 kernel、intrinsic 合同及包内容均未在本次接续中修改，无修复变体、无 git 提交。复用及节省估计沿用前文；本次仅完成交接核验和报告收尾。需要监督者处理的事项仅为汇总 [VEKTO-C-候选]/[VEKTO-R-候选] 供用户最终确认；没有遗留证明缺口或待跑长命令。精确累计 token/CPU/RSS 仍由监督者事件流统计，记 NR，不填零。
