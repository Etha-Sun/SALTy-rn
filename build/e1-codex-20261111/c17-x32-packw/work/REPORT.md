# MSG-20 最终结果（本节优先）

**批准修复版的完整门禁与只复制 pkg 的搬移完整门禁均已通过：rc=0、partial=false、passed=true。** 原始 A/Bopt 的完整打包状态仍不等价；批准的 Bopt_fixed 在明确模型条件下与 A 等价。

- 正式完整门禁：[status.json](runs/msg20-full-gate-03/status.json)。
- pkg-only 搬移完整门禁：[保存的 status.json](runs/msg20-relocated-full-gate-status.json)，实际位置与命令见 [location](runs/msg20-relocation-location.json)。
- 包内终态：[verification.json](pkg/verification.json)。两次重放的输入 ledger/checker 哈希完全一致；完整输入快照保存在 evidence/ledger.replayed-input.json。当前 ledger 只更新终态元数据，所有源码 pins 和证明配置均不变。

A 为228字段/18策略；B 的 VLEN128/256/512 各265字段/15策略，三个 CheckedRvv : VC_Correct 均从源码重新编译；比较器每profile12字段，包含observer；完整实际前提的构造性heap witness及92项变异守卫通过。实际合同81声明/255变异拒绝，全部实际调用闭包通过。B1文本扫描及负控、统一假设白名单、冻结源码/pins/无offset补丁复核均通过；没有新公理或 addr_of_arrow_field_inv。

每次完整门禁都重跑原生20×3276与生成体40×2520次全状态调用，执行真实原C及生成copy/get/set函数体；原版最小C/QEMU反例重新复现。批准的两处直接vsse32和NULL header vl2补丁未变，A源码tokens与Require未变；使用发布的v1.6.6 where(sparse)合同，不自定义intrinsic合同或增加输出初始化前提。

结论是固定三种VLEN、钉住frontend/lowering与共享intrinsic合同边界内的QCP C源码部分正确性。保留C-018输入/输出分离和extra_bytes%4=0条件（普通f32 FC实际extra_bytes=0的依据在L1）；x32按原始UInt32位模式搬运，没有增加NaN前提。未单独证明终止性、未证明编译器到ISA等价，硬件性能未测。所有批次jobs=32、Coq单进程16GiB及有限外层时间，无战术级timeout。没有提交Git commit，未改动无关工作。

保留门禁01/02的比较器策略解析失败及修正经过。它们不是最终通过记录；最终两轮使用同一封存输入，没有拼接不同候选的局部结果。下文为过程记录和历史状态。

---

# MSG-20 / v1.6.6 过程记录（终态见顶部）

以下段落保留搬移复验完成前的进展时点。

批准修复版的完整新鲜门禁已通过（msg20-full-gate-03，rc=0、partial=false、passed=true），pkg-only 搬移完整门禁运行中。已完整读取指定交接与共同要求；原包备份在 history/pre-msg20/pkg。

库已钉 v1.6.6（SHA256SUMS 的 SHA256：27623ca91efdc62e9db33c2dad5bed71fd4fceab478b3bcbd881ed66da60dc09），工具 v1.21.0 哈希未变，外部既有 pins 无漂移。批准的直接 vsse32 两处及 NULL header vl2 补丁不变。接入发布的可选 sparse 头与 where(sparse)，未自定义或修改 intrinsic 合同、C tokens 或 Require。

最终 QCP-05 三种 VLEN 均完整生成各265接口字段（528个 Definition 不是接口字段分母）。源码 C tokens、原 Require 不变；clamp 汇合注释只携带原 Require 可推出的初始参数谓词。开发重放现已 **795/795字段逐项编译**，各profile265/265，汇总为 runs/msg20-closed-summary.json；涵盖全部安全、资源、NC4/NC2/奇数尾入口/推进/退出、组重启和完成。

包内已集成 B 的完整新鲜重放器 proof/rvv/replay.py：重新编译全部数学模块和15策略，重新生成三profile整核goal，按全部接口字段组装 CheckedRvv : VC_Correct，并执行 B1 和白名单。默认 check.py 已接入 A、B、比较器、完整实际前提堆 witness、共享合同审计、实际调用闭包、原生/生成体差分和原始 C/QEMU 反例。

当前 runs/msg20-full-gate-01 是封存前的集成诊断；**正式完整封存重放 runs/msg20-full-gate-03 已通过**：rc=0、partial=false、passed=true，2204.018秒；13项门禁全部通过。msg20-full-gate-01/02 的 A 均已新鲜闭合228/228，但比较器使用全局新增稀疏策略时因 C 环境无 rv_sparse_undef 声明而策略解析失败（非反例、非证明失败）；已为比较器恢复与全局已证策略严格同前缀的12条适用策略。新增 B 完整重放器的独立集成检查 msg20-b-integration-01 已全部通过：三种VLEN各265字段、15策略及三个CheckedRvv : VC_Correct，白名单通过；组件rc=3，仍不能替代正式完整门禁。A 228字段/18策略，B 三profile各265字段/15策略，比较器三profile各12字段及完整实际前提堆witness/92变异，实际合同81声明/255变异，完整调用闭包和最终pins复核全部通过。当前已只复制pkg/到/tmp新目录，正在从空replay目录执行第二次完整门禁；位置与完整命令见 runs/msg20-relocation-location.json。

未新增条件/公理，未缩小输入域，未改变 kernel 或 intrinsic 合同；性能仍未测。所有新批次 jobs=32，单进程外层有限时限/内存。当前没有库/工具缺项需要裁定，继续源码证明与完整门禁。

---

# MSG-08b / v1.6.5 历史结果

整核等价尚未证明。原始 A/Bopt 的完整输出状态不等价；批准的 Bopt_fixed 保留向量实现并通过有限差分。完整门禁仍为 partial，不能返回成功 rc=0。

## 已建立的证据

- A 的原 C tokens 和 Require 均未修改。仅用注释携带原有10个参数等式的纯谓词，完成228/228源码VC及18条策略，组成CheckedNeon。v1.6.4下只复制pkg的新目录重放通过；v1.6.5最终重放也通过，见runs/msg08b-v165-neon-relocation-record-01/。
- 比较器三个VLEN各12项源码VC_Correct，其中各2项检查实际pw_read_output函数体。v1.6.4搬移重放通过；当前声明审计75项、237次变异拒绝、无缺失声明。实际Require守卫保护22项纯前提及空间前提，参数/模型witness23项和完整堆witness已连接，92次变异全部被拒绝。
- 新增构造性完整前提witness：在实际Snaive_C_Rules64内存模型中构造24字节堆（两字输入、四字输出），与既有具体参数witness合并，证明实际Require非空。见runs/msg08b-heap-witness-03/，假设仅函数外延性、命题外延性，均在白名单内；已整理进pkg/spec/HeapFacts.v和pkg/proof/comparator/HeapWitness.v。包内命名空间的fresh搬移重放也通过，见runs/msg08b-v165-comparator-relocation-record-01/。
- 原始B三种VLEN各生成282字段，各闭合169项（154安全/纯逻辑、15资源），合计507份源码配方已归档pkg/proof/original-prefix/。它们使用本任务此前fresh建立的数学缓存；不是当前修复版的源码证明，也不是完整VC_Correct。原版参考后置条件已知不成立，不尝试证明它为真。
- 七个可用源码goal文件（A、比较器三份、原B三份）的B1文本扫描均未发现重复地址，且重复地址负控被检出，见runs/msg08b-b1-all-available-source-goals-01.json。扫描仅检查文本地址的points-to/UndefStructPred，不检查数组和不透明谓词。
- 调用清单覆盖12个单元，未知helper变异12次均被检出，见runs/msg08b-v165-call-inventory-linked-01.json。A和observer与实际已检查的源码逐字绑定；完整调用闭包唯一未闭合的源码函数体是Bopt_fixed。

原版最小反例：g=nc=kc=1、NULL bias、活动权重0x40000000、四字输出初值0xdeadbeef。A及修复版结果[0,0,0x40000000,0xdeadbeef]，原B为[0,0xdeadbeef,0x40000000,0]。14个真实C/QEMU配置均复现，输入保持不变，输入输出分离，见runs/msg08b-witness-native-02/。

## 修复与版本

批准修复为两处直接vsse32(stride=8)及NULL-bias header的vl1改vl2，2个逻辑改动点、3处位置，C +3/−9。补丁fuzz=0、无offset重放；向量循环和完整通道vsseg2均保留，无helper。原C差分20×3276=65520次，生成copy体及六侧差分40×2520=100800次，均符合完整输出oracle，包含间隔和尾字；硬件性能未测。

当前钉住工具v1.21（431eba80b86ab16821d5ba05bcbd7babbae20226ba84a02fbeccb8677292c37c）及库v1.6.5（SHA256SUMS的SHA256：9d9039c51f3ea83aa56551667deec80f538182e137c2a58e3f25235a48bedf18）。277文件清单全部校验；实际使用的9个库文件与v1.6.4逐字相同。三侧重新lower的11份C/头文件tokens与此前相同，三种VLEN的QCP输入归一化策略路径后逐字相同，见runs/msg08b-v165-adoption-01/及msg08b-v165-input-audit-01/。没有为c17引入floor相关条件。

## 条件和范围

固定RVV VLEN=128/256/512、SEW32、LMUL1/2；不声称任意硬件VLEN。使用[VEKTO-C-018]输入/输出分离，允许readonly bias/weights相互别名。extra_bytes%4=0沿用存储模型，真实普通f32 FC路径extra_weights_bytes=0，依据见pkg/evidence/L1.md。保留所有输出槽、间隔及初始化状态，不要求输出预先清零或初始化。所有新批次jobs=32，Coq外层有限时间与16GiB上限，共享32槽，无战术级timeout。

## 需要监督者

v1.6.5虽已有vsse32名称，但唯一规格要求整个连续窗口UIntArray.full已初始化。stride=8、vl>=2的窗口包含未写间隔；原规格允许这些间隔未初始化，无法调用现有合同。即使vl=1，首次写入的活动字也可未初始化。v1.6.4三profile实测均在该Require停止（158.571/160.386/162.585秒），没有完整goal。v1.6.5相应库文件和QCP输入逐字相同，未重复相同失败。请维护者提供可靠的具名稀疏存储规格或审核过的新provider/别名路径，活动位置可未初始化，未写位置由frame保持，详见REQUEST-INTRINSIC.md。没有定义本地intrinsic合同或缩小输入域绕过。

获得适用合同后，仍需Bopt_fixed完整源码VC_Correct、与已检查A/比较器/堆witness组成完整调用闭包，以及完整门禁与只复制pkg的完整门禁rc=0。当前组件通过不授予上述信用。默认门禁只核对pins与fuzz=0补丁后返回3，不冒充完整门禁；最新只复制pkg的记录见runs/msg08b-v165-sealed-default-gate-01.log。最新native只复制pkg重放20×3276次通过，见runs/msg08b-v165-native-relocation-record-01/。源码VC按QCP部分正确性解释，采用钉住的lowering/前端及审阅的intrinsic模型；未单独声称C程序终止定理。

## 复用与重试

复用已有状态/布局模型、借还引理、参考程序模型、native oracle/driver和此前本任务的证明配方；新增参数事实传递、可靠策略、A源码闭包、比较器实际读取证明、完整堆witness和门禁守卫。没有成本对照，节省比例及token/费用未知。

失败日志全部保留：显式重复10绑定的早期注释版存在资源限额问题，最终使用等价单谓词注释；未采用人工n=n兼容改写。新库首次搬移被共享工具升级的pin漂移正确拦截，后找到完全同哈希冻结v1.19，再按发布通知接入v1.21。v165接入脚本一次语法错误在任何包修改前停止，修正后通过。堆witness先修显式imports，再把已计算的常量命题交给构造性逻辑化简，未添加假设；见heap-facts-01..04、heap-witness-01..03。原B资源14及17以后未闭合/超时项不授予信用，保留记录并停止相同盲试。

---

# 以下为历史记录（上文优先）

# MSG-08b 最新续做状态（覆盖以下历史记录）

原始 A/Bopt 的完整输出状态不等价，原始反例仍为主结果。批准的直接 vsse32 修复已通过有限原生差分，但整核等价尚未证明，所有组件门禁仍返回 partial、rc=3。

- 原版 A：仅补充注释中的初始参数谓词，不改 C tokens 或 Require。228/228 源码 VC 与18条策略已组成 CheckedNeon，并在只复制 pkg 的新目录从源码重放通过，见 runs/msg08b-neon-relocation-record-final-01/。长度注释版225项、显式10绑定版及其超时仅为历史诊断。
- 比较器：三个 VLEN 各12项 VC_Correct 已在只复制 pkg 的目录 fresh 重放，见 runs/msg08b-comparator-relocation-record-final-01/。不表示 B 函数体已证明。实际 Require 与已编译纯模型 witness 对应的守卫拒绝89个变异，见 runs/msg08b-witness-require-gate-02.json；堆满足性尚未证明。
- 原始 B：三个 VLEN 整核 QCP 均成功生成282字段。每个 profile 的154个安全/纯逻辑字段已闭合（合计462），见 original-rvv-sample-01、original-rvv-vcs-01/02（均带 msg08b 前缀）。原版不满足参考后置条件，未构造也不声称完整 VC_Correct。另有部分资源字段通过，完整清单以对应 status.json 为准。
- B1 扫描已覆盖 A、比较器一个 profile 和原 B 一个 profile，均无文本重复地址，且重复地址负控被拒绝，见 runs/msg08b-b1-scan-01.json。扫描器不检查数组和不透明谓词，尚非全部最终 goals 的 B1 验收。

已收到监督者 MSG-12a-v164.md，并逐项校验统一库 v1.6.4 的269文件（SHA256SUMS 的 SHA256 为80810173870db8d0b1d5d95e043eeb2b20af8c27ce44def58a650b30656ce55d）。数学依赖和12条基础策略均在新版本下从源码重编通过，见 runs/msg08b-v164-models-01/。

当前库缺项已经细化：vsse32 名称存在，但唯一规格要求已初始化的连续窗口；本规格允许未初始化的未写间隔。修复版三种 VLEN 均在该调用 Require 处停止（158.571/160.386/162.585秒），没有完整 goal，见 runs/msg08b-fixed-v164-qcp-01/。需维护者增加保留可未初始化间隔的共享规格，详见 REQUEST-INTRINSIC.md。未补本地 intrinsic 合同、未增加输出清零或初始化前提。

v1.6.4 的新搬移重放首次被工具 pin 正确拦截：共享工具脚本已升级 v1.21，而包钉住 v1.19。正在查找冻结 v1.19 原哈希副本，不把该失败算作证明失败或成功。其余独立工件检查继续。

---

# MSG-08b 早期续做记录（历史）

已完整读取 MSG-08b-c17.md 与 E1-COMMON.zh-CN.md。整核证明尚未完成；默认完整门禁保持 partial，不授予成功 rc=0。

- 按 FIX-APPROVAL.md 末尾修订，去掉 helper，两处直接 vsse32 调用，NULL bias header 使用 vl2；C +3/−9。fuzz=0 无 offset 重放通过（runs/msg08b-patch-replay-01）。旧 helper 包完整归档 history/pre-msg08b-pkg/。
- 规则工具 v1.19.0 当前变体 lowering 成功：58 次重写、0 拒绝，pkg/proof/lowered-fixed 已更新。VECPARAM/VECCALL 旧阻塞已解除；不得继续把旧 helper 限制列为当前阻塞。
- 原 C 差分 20×3276=65520 次调用通过（runs/msg08b-native-01），生成 copy 函数体与全部六侧差分 40×2520=100800 次通过（runs/msg08b-lowered-difftest-01）。汇编保留 vsse32 与完整通道 vsseg2，无 helper。硬件性能未测。
- 原版 A 仍未改 C tokens 或输入 Require。仅注释补充已由寄存器资源推出的 Zlength(V00)=4。fresh QCP 生成228项（runs/msg08b-neon-length-qcp-01）；长度注释 goal 下225个不同字段已有闭合编译记录，尚未组成完整 VC_Correct。记录分布于 msg08b-neon-vcs-01、pure-tuple-01、cases-06/07、init-01、resources-01、mixed-02、header-07、header-null-03、pair-step-04、pair-step-null-01、pair-one-02、pair-one-null-01、joins-06、joins-03(仅7)、odd-step-01、odd-step-null-01、odd-header-02、odd-header-null-01、tile-exit-04、group-even-02、group-odd-01。该版剩余三个10系列义务缺初始参数对应事实，须补注释。
- 比较器三个 VLEN 分别完成12项源级 VC_Correct（runs/msg08b-spec-proofs-01/v*/Closed3.v）；它调用两侧合同，不代表两侧函数体已证明。实际 observer 函数体在两版 QEMU 两 ISA 下执行通过（runs/msg08b-observer-native-02），观察资源策略已编译可靠性证明。
- 合同审计检查72个声明、拒绝228次变异（runs/msg08b-contract-audit-03.json），唯一缺项是三个 profile 的共享 vsse32 合同；partial=true。未自定义 intrinsic 合同。
- 参数/模型非空 witness 编译通过（runs/msg08b-spec-witness-02），不冒称堆满足性已证。实际最小反例14配置通过（runs/msg08b-witness-native-02）：g=nc=kc=1、NULL bias、四字初值deadbeef，A/修复版为[0,0,40000000,deadbeef]，原 B 为[0,deadbeef,40000000,0]；输入保持不变，输出范围与输入分离。
- RVV 仅注释增加两处 NC2 汇合 Assert，三个 profile 作用域审计名称遗漏为0（runs/msg08b-rvv-join-generation-03），尚未据此声称新 B 的 QCP 或 VC 通过。

原参数事实传递的续做：已定位组循环重入时遗失初始参数绑定，仅改注释把原 Require 的10个绑定保留进全部 Inv/Assert；函数 Require 和 C tokens 均未变。新 goal 仍228项（runs/msg08b-neon-prestate-qcp-01，227.675秒）。该 goal 第一批191/228编译通过，3个重入义务另用明确绑定/地址化简后通过（runs/msg08b-neon-prestate-restart-04）；其余资源/汇合义务多项达到600秒外层限额，不授予信用。只放外层的诊断版本生成成功，但11系列仍丢原参数绑定，未采用。正在检查确定性资源预处理，并把相同10个绑定封装为单个纯谓词减少注释重复；不引入新公理或输入条件。

A的18条策略已fresh生成并编译（runs/msg08b-neon-strategy-fresh-01）；与原goal所用策略接口逐字相同。部分证明源整理进pkg/proof/neon，仍未宣称完整VC_Correct。72声明/228变异审计已再次覆盖新A源和三VLEN的RVV汇合源，唯一缺项仍是vsse32（runs/msg08b-contract-audit-05.json）。只复制pkg的native门禁重放通过，rc=3、partial=true、passed=false（runs/msg08b-relocation-record-01/status.json）；不是完整门禁。当前守卫pins与fuzz=0补丁重放也通过（runs/msg08b-partial-pin-gate-01）。

需要监督者：共享 intrinsics-v1.6.3 尚未发布，等待 vsse32 合同通知；其余 A 证明及门禁工件工作继续进行。没有借此停止本轮。

重试均保留日志。header 义务先补余数/商转换，再处理地址常量表达；未修改合同或 C。native witness 一次60秒外层时限到期，同一二进制同一命令180秒重跑通过，原因未确定；后续完整14配置180秒批次全部通过。新批次 jobs=32，Coq 外层有限时限及16GiB上限，无战术级 timeout；未提交 git。

---

# MSG-07a 执行结果（2026-11-12，本节覆盖后文旧状态）

已完整读取 MSG-07a-c17.md、最新完整 E1-COMMON 和 FIX-APPROVAL.md，按批准方案完成向量修复。**整核目标仍未完成；没有完整成功 rc=0。** 旧标量修复和整个旧包完整归档到 history/pre-msg07a-pkg/，不继续用于当前变体证明或有限测试。

## 当前批准的修复及 native 证据

- pkg/variants/Bopt_fixed-padding.patch：2 个逻辑改动点、3 个主函数位置加1个共用 static inline，C +7/−9。两个奇数尾部用 stride=8 的 vsse32 向量写入；NULL bias header 长度1改vl2。保留所有向量循环、NC4/NC2 调度和完整通道段存储。fuzz=0、无 offset 重放，变体逐字相同；批准/提案及哈希已存入 pkg/evidence/，重放状态见 runs/msg07a-patch-replay-01/status.json。
- 新变体 SHA256：0ba94f76abb5a463323ce49ade1c9a96351cf848ee295d8ff4850ab4be5c79cf；补丁 SHA256：4c3e7d99255752bce3b7ac702d8029c3a81afcc09d33a14f106380f7500faefb。
- 新 pkg/difftest/run_native.py 复用既有 native driver、索引 oracle、QEMU 和资源 runner；实际执行冻结 A、冻结 Bopt 与新修复版原 C/helper 函数体，不执行旧 lowered-fixed。20配置 × 3276例 = 65520次调用，完整输出状态逐字符合各自 oracle。覆盖两版QEMU、VLEN128/256/512、7.2全1尾策略、g=1/2/3、奇偶nc、kc到65（跨最大e32m2 VLMAX=32）、bias有/无、非零/零填充和extra_bytes间隔、尾部8字。每份原版对照936例不等，其余2340例相同；原版反例保留。native直跑88.925秒，见 runs/msg07a-native-01/result.json。
- runs/msg07a-native-01/fixed.s 中两处 vsse32.v，完整通道仍为vsseg2e32.v；无helper实体或调用，确认O2下内联。**硬件性能未测**，不从汇编或QEMU推断无退化。
- 只复制pkg到 /tmp/c17-msg07a-native-relocated-01/pkg，从空目录执行 `python3 proof/check.py --jobs 32 --native-only --run-dir <empty>`，重跑相同native证据，145.570秒，**rc=3、partial=true、passed=false**。摘要复制到 runs/msg07a-relocation-record-01/status.json。这是有限native门禁搬移重放，不是完整证明门禁。后续只补正文/ledger记录，执行代码与变体未再改动。

## 原版 A 与前端定位进展

- 最新完整注释去掉未签字的n=n后，189.698秒rc=-11；源C tokens与原版A相同CPP层级生成体一致，见 runs/msg07a-neon-original-qcp-01。
- 新发现：在NC2 for和后续if之间插入保留全部活跃量/资源/状态的汇合Assert，可避免该故障，**只改注释，不改C**。最新整核A 184.080秒生成成功，rc=0；完整VC接口分母为228，不再未知。见 runs/msg07a-neon-assert-qcp-01；可复现生成器 experiments/msg07a/gen_neon_assert.py 已逐字重放。
- 两个控制流微例分别实现全部17项VC_Correct并fresh编译，白名单通过，无新公理或战术级timeout；见 runs/msg07a-control-proofs-02。微例只算定位证据。
- 原版A 228项源级义务已全部有第一轮检查记录。经定向补充，**151个不同字段有本轮编译闭合记录，77个尚未闭合**，包括所有3个返回义务已闭合。汇总及每个源文件/哈希/白名单结果见 runs/msg07a-neon-summary-01/status.json。尚未实现完整VC_Correct、非空witness/完整调用闭包，不授予整核信用。数学依赖复用本任务此前fresh编译的缓存，未声称为搬移后的完整fresh重编。
- 进一步结论和复现边界见 QCP-JOIN-FINDING.md。新RVV整核尚未验证汇合注释是否同样有效；不能从微例或A直接推广。旧作废标量变体+n=n生成成功仅为历史诊断。

## 需要监督者/维护者

1. v1.6.3 的 vsse32_v_u32m2 合同尚未通知完成，本轮检查时发布目录仍不存在。不定义本地intrinsic合同、不运行新修复版QCP。
2. 实测工具v1.19.0也拒绝批准helper：VECPARAM（向量形参）、VECCALL（带向量实参的普通调用），rc=1、rewrites=0。见 runs/msg07a-lowering-probe-01 和 REQUEST-INTRINSIC.md；需用户helper向量参数/调用规则或工具可靠内联规则，保持批准变体不变。不能仅补vsse32合同便假定工具支持已齐。
3. 工具/库到位后重新lower并钉住新产物，再把评论汇合方案试到新RVV整核；继续A剩余77项、B与比较器源级VC、两侧合同逐字/变异、B1、call closure、witness和完整搬移门禁。批准修复不等于批准n=n人工兼容改写；当前A路线已不需要该改写。

默认check.py在repair_transition状态核对pins和补丁后返回rc=3，避免误执行包中旧lowered-fixed。`--native-only`可独立重放批准修复证据，仍返回rc=3。完整门禁尚不可交付。

## 本轮失败与复用记录

control-assert-01缺策略目录属环境错误；02遗漏nc>0保留产生未闭合义务，03补回源前提后微例闭包通过。A批次01的布局自动导入早于依赖编译，已按依赖顺序修复到02；这是runner依赖错误。第一轮普通自动化139/228闭合；部分partial字段需先展开pure→aux，另一些是forall形状，错误统一套用intros导致脚本错误，未冒充反例。其余达到90/120秒外层限制的义务均记未完成，不是战术级timeout，不重复相同运行。日志均保留。返回义务定向使用最终group-state等式和零长undef数组恒等式闭合。

复用driver/oracle/native runner、原版A最新完整注释、数学缓存与策略；新增最小向量修复、native专项门禁、注释汇合诊断及A义务源码。没有受控成本对照，不估造节省比例；token/费用不可观测，写未知。所有新批次配置jobs=32、每个证明进程有有限外层时间和16GiB预算。未提交git、未修改本work外的项目文件。

---

# MSG-06c 定位与续做（进行中，2026-11-12）

已完整读取MSG-06c及最新共同要求。下面新增记录尚未代表整核完成；此前证据保留在本文后及history/msg06c/。

作用域AST审计发现两处外层do Inv遗漏packed_weights，已只改注释补上下一组起点关系。新审计覆盖12 Inv和clamp前汇合Assert，C参数/局部名称遗漏为0。单独补packed_weights仍会在外层do再次进入、处理已解析NC4 Inv后，进入后继if控制流时原生信号11；因此不能把QCP-007候选说成充分根因。

原问题已缩成12行控制流例：control-for-if在0.476秒rc=-11；只插入n=n的control-for-selfassign-if在0.476秒rc=0。while改写对照也生成成功；单独hoist n仍rc=-11。支持QCP-006的for/if控制流定位，但不从小例直接授予整核信用。完整128位原注释trace1211.167秒rc=-11，补packed_weights版1274.591秒rc=-11，最后控制流一致。具体源/命令/状态在runs/msg06c-localize-01/。

三个前缀切片成功生成260/304/336个VC，分别止于首对store、第二tuple copy、完整NC4循环。空函数、标量及零向量前缀也成功。仅为定位，均非整核证明。GDB ptrace被环境拒绝；诊断进程内栈采样留在runs/msg06c-stack-sample-01，无正式信用，未修改QCP二进制。栈样本显示过递归析构和输出位置，不能据此确定最终信号11的同源栈。

沿用包外Bfix两处n=n兼容补丁，叠加正确注释重跑；另加clamp后汇合Assert，明确保留所有13个活跃C变量及完整输入/输出状态，用于合并vl2分支。两种完整候选仍在运行，未批准，不进pkg。A对应的一处n=n候选在manual-rewrites/neon-selfassign-review，补丁及哈希已准备，native复检进行中。等价依据同现有普通非volatile已初始化局部同值赋回说明；用户签字前不入正式包。

NEON旧where(default)诊断已被微例澄清：无循环单次调用就以0.383秒触发信号11；未命名调用实际选partial。因此不把此前47.645秒归因于NEON整核循环。现保留统一库partial合同，显式绑定getter逻辑列表，已越过向量余数和bias标量读取；第18条资源借用策略已完整编译。当前继续处理NULL尾部+0地址的两字窗口。未修改任何intrinsic合同或C token（兼容候选n=n另行登记）。

标量读/写/复制三个完整诊断组件的7个VC已fresh编译闭合，并实现对应VC_Correct模块；源、证明和命令在runs/msg06c-scalar-proofs-03。只计组件信用，尚不授予父kernel信用。

---

# c17：原版反例、修复变体与部分证明证据

已完整读取 BRIEF、MSG-03b-v16、MSG-04b-c17 及最新 E1-COMMON，并按授权继续第二阶段。**整核目标尚未完成，不能交付 rc=0。** 原始 A/Bopt 全 packed-buffer 状态不等价；Bopt_fixed 已实现并通过有限差分。NEON R52 已解除旧阻塞；当前 RVV 整核 QCP 生成发生原生信号11，见“需要监督者”。

## 结论和反例

最小例：g=nc=kc=1，nr=2，kr=sr=1，extra_bytes=0，输出初值每字0xdeadbeef，weights[0]=0x40000000。

| bias | A头四字 | Bopt头四字 |
|---|---|---|
| 有，0x3f800000 | 3f800000 deadbeef 40000000 deadbeef | 3f800000 deadbeef 40000000 00000000 |
| NULL | 00000000 00000000 40000000 deadbeef | 00000000 deadbeef 40000000 00000000 |

冻结 C 原件在 QEMU 的128/256/512位均复现。ProgramCounterexamples.v 从正常 storage 前提出发，证明参考程序模型保留空洞、NULL header清零两字，连接任意初始tuple和N=8/16/32的统一库负结果。四条 Print Assumptions 均闭合；这不是整个原始 C 函数到参考模型的精化证明。

XNNPACK @867d5a34 的 NR2 packer 调用允许单输出通道；普通 f32、无cache路径不保证清零，用户allocator可以返回已初始化非零内存。C及AArch64 assembly GEMM消费者确实读取两个bias/权重槽，符合BRIEF“会读则按bug处理”的观察决定。只存有效lane，故**未声称最终应用数值输出不同**。完整一手代码位置见 pkg/evidence/L1.md。没有以偶数NC、输出清零或忽略填充缩域。

## 条件和修复变体

[VEKTO-C-018] 输入/输出分离沿用已定政策。复用共享输入映射允许 bias/weights 只读别名；不新增输入间分离。

[VEKTO-C-候选] 复用状态模型的 extra_bytes%4=0，明确列入 storage 前提；依据为实际普通f32 FC路径 extra_weights_bytes=0：fully-connected-nc.c:1233–1244，325–333。正常对齐、分配范围和无地址环绕亦在 pw_program_storage 中显式保留。未声称任意非4倍数字节间隔已证。

[VEKTO-V-候选] pkg/variants/Bopt_fixed-padding.patch：两处奇数NC权重尾部改成只读写实际通道，packed指针仍跨两字；NULL尾header的store由1字改为2字。其余完整通道对优化逐字保持，修复后闲置的zero初始化未顺手删除。补丁对冻结Bopt零fuzz、无offset重放得到包内变体，再由规则工具lowering。按MSG-04b无需签字即可继续证明，等待监督者预审登记。尾部标量化的性能未测。

## 已完成验证

- 库v1.6.1 SHA256SUMS的sha256为ccf10628…0037b，清单校验通过；17个原版调用及生成copy/get/set声明覆盖，新增audit明确只算名称覆盖，不算完整call closure。未自定义或修改intrinsic合同。
- 规则工具v1.19.0：A37、Bopt64、Bopt_fixed58 rewrites；全产物空目录逐字重放。R52处理tuple分量与LD2 lane，旧R31关闭。
- A/Bopt/Bopt_fixed及各工具生成体，两版QEMU（7.2、11.1.3）、RVV128/256/512、7.2全1尾策略，共40配置×2520例=100800次kernel调用。原版对照每配置720例不同、1800例相同；修复体完整状态与A一致，各生成体与对应原件一致。包含extra_bytes和尾部8字，按独立索引oracle逐字比较。NEON生成helper以QCP_XC_ALIASCHECK=1执行，RVV copy体真实执行，driver没有重定义。
- Fresh Coq重编34个模块，包含复用22个状态数学模块、统一库模型及两份新增NEON facts、输入/输出借还、状态进展、store引理、负例和12条策略。StrategyCheck生成接口后，CheckedStrategies实现全部12项并编译；Print Assumptions仅白名单依赖，无addr_of_arrow_field_inv、新公理、Admitted或战术级timeout。没有复制历史.vo，也不沿用旧intrinsic合同或旧整核证书。
- 完整RVV生成器保留全pw_program后状态，12处loop Inv，注释前后C token完全相同；CPP必须保留合同注释，并拒绝zero-VC输出。三种VLEN使用独立合同，库头逐字比较及两种变异检测已实现。此局部门禁不代替完整两侧合同/变异、B1、call closure或源级VC闭包。

Fresh证据重放 `runs/check-v161-01` 返回rc=3、partial=true、passed=false。之后把当时的pkg复制到 `/tmp/c17-v161-relocated-01/pkg`，执行：
```
python3 /tmp/c17-v161-relocated-01/pkg/proof/check.py --jobs 32 --evidence-only --run-dir /tmp/c17-v161-relocated-01/run
```
搬移后全部9项已实现门禁通过，仍为 **rc=3、partial=true、passed=false**，200.314秒，UTC 2026-11-12T07:14:08.218659+00:00 至 2026-11-12T07:17:28.532327+00:00。所有40配置完整状态差分和34模块/12策略fresh编译均在搬移位置重新执行。完整原始命令/日志保存在该run，摘要复制到本work的runs/relocation-record-01，顶层日志为runs/check-relocated-v161-01.log。随后仅补录工具请求的已结束诊断状态并更新相应哈希；代码/模型/生成体未变。未把部分门禁说成完整成功。

默认命令会在证据门禁后运行三份1800秒整核QCP生成；`--evidence-only`用于独立重放已完成证据，显式跳过生成，不能输出完整成功。

## 复用与新增

复用旧packw的22个状态/布局/访问数学文件（来源见spec/reuse.json）、统一库1.6.1和规则工具1.19，以及w22的空目录/status/partial设计。旧手工改写C、旧intrinsic合同及旧证明记录不计新目标信用。复用避免重写至少17项intrinsic语义及22个数学模块；没有受控成本比较，不虚构节省小时/比例。

新增三处修复补丁、完整状态差分与索引oracle、9条负例/诊断事实、借还及store事实、进展状态、12条可靠策略、全RVV注释生成器、资源有界runner与partial checker。精确token/费用由平台usage统计，本worker不可观测。

## 需要监督者

1. **RVV整核QCP原生信号11。** runs/rvv-full-01的128/256/512分别1083.843、1089.461、1071.837秒后rc=-11；无完整goal，stderr空。不算超时、已失败VC或证明通过。当前库1.6.1/工具1.19的带256MiB stack及资源监测复跑（runs/rvv-v161-stack-01）也在1256.459秒后rc=-11，未超时、无完整goal；峰值RSS 444516KiB、VM 446776KiB，远低于32GiB AS上限。增大stack没有解决异常。32workers，每进程32GiB AS/1800秒。尚未证明根因，不直接归咎于intrinsic库，也不从旧未采样记录推断内存耗尽。
2. 包外manual-rewrites/准备了两条n=n的最小兼容候选，隔离诊断使用冻结故障输入，不进入pkg、不计正式信用；1800.248秒后外层超时rc=124，无完整goal，不能声称该候选有效。候选另有9配置×2520例完整状态差分通过，作为包外审核证据。形状类似QCP-006，但未确认同源。其等价说明、补丁、哈希供审阅；优先请工具维护者定位/加入确定性规则。若人工采用，E1-COMMON“源码改写”明确要求“监督者预审、用户签字，签字前不进包”；语义修复授权不覆盖该兼容改写。
3. 解除异常后仍需完整A/Bfix/比较器所有源级VC、完整合同逐字/变异、B1、call closure、witness和fresh全门禁。当前包不伪造这些门禁、不把有限测试或模型引理计作整核证明。Bopt_fixed的变体预审与兼容补丁签字是两个不同事项。

复跑命令（本work）：
```
python3 pkg/proof/check.py --jobs 32 --run-dir /absolute/empty/run-directory
```
没有单次超过两小时命令；未在工作区外改文件、未提交git，外部并发修改原样保留。

## 重试记录

历史v1.5/v1.6报告和工具生成物保留在history/，旧缺库和R31已关闭。首次CPP没保留注释导致zero-VC的伪成功被识别、无信用；随后加-CC及合同/Inv/非空VC检查。策略初版笛卡尔地址匹配慢，改共享参数和精确地址，并重新证明全部策略。do Inv位置、存活bias寄存器和字指针尺度均依据实际QCP报错修正，不改C token/post。

rvv-proof-14外层900秒超时；rvv-proof-15-trace180秒用于定位，已越过tuple copy/store；copy-probe-03证明前端可处理copy链但在store footprint匹配处失败，不是整核证明。rvv-full-01三份信号11后停止盲试；当前隔离诊断和资源监测分别只验证具体兼容/栈假设。最新34模块完整重编和12策略通过，不再重复相同义务。


## 包外 NEON 开发补充

R52解除后继续建立NEON完整post/5处Inv的注释单元，C tokens保持原生成体不变。mixed资源匹配、条件bias窗口及显式2字store的开发策略共17项已由StrategyCheck接口全部实现并fresh编译、白名单检查（runs/neon-strategy-03/result.json），不进当前pkg门禁、不计源级证明。QCP已越过tuple初始化和bias读写，最新KC store匹配诊断见runs/neon-qcp-07。生成器、可靠策略和准确的中间停止点在experiments/README.md，方便继续；未把此进展说成NEON整核已完成。


最终文档补录后，pkg再次复制到 /tmp/c17-v161-relocated-02/pkg，并从空目录重放全部已实现门禁（--jobs 32 --evidence-only）。结果为rc=3、partial=true、passed=false，218.892秒；9项证据门禁通过。命令及摘要见runs/relocation-record-02/status.json、runs/check-relocated-v161-02.log。此第二次搬移使用当前包的ledger，代码/模型/生成物与第一次相同。


NEON最后一轮（runs/neon-qcp-11）尝试显式where(default)选择现有完整状态合同后，47.645秒以rc=-11结束，stderr空、无完整goal。此前trace已确认省略where(partial)仍选partial，X不属于该spec；Given V00的注释作用域另按QCP tutorial处理。这里尚不能确认default选择是否正确处理，亦不确认与RVV同源。冻结输入、17策略、CheckedStrategies源及接口和哈希在runs/neon-qcp-11/snapshot；所有诊断已结束。开发单元和17策略不混入已搬移复检的pkg；pkg的107个pins与第二份搬移副本逐项相同。整核VC分母仍未知，不填写成功数或rc=0。

末尾直接把CPP后的诊断单元与CPP前源码比较tokens时，因assert/分支宏展开而不等；改为相同CPP层级比较后，fresh生成器与冻结诊断C tokens完全相同（runs/neon-generation-final）。生成器自身在CPP之前的“只插入注释”检查亦通过。
