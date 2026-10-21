# f32-vsqrt 第三轮独立诊断

基线为 `feat/shim-c@1b5c4625`。本目录目前没有新增整核准入；公开
`spec.h`、普通 C、共享 shim、历史模型和历史结果均未修改。

当前冻结候选是 [v38](candidate-harness-v38/README.zh-CN.md)，proof
`9c41c8b3e884b09375b506377cb2ed2d181bc1f956dba8b92b50609a85c94cfa`。
root fresh完整35函数作用域 **581/582**（587.084秒），582 unique IDs；同一份
完整raw的equivalent **245/245**，唯一未证为原scalar `sqrt_ieee_value`。
完整调用范围审计无可达body遗漏、无未解析/间接调用；新增9条实际前提全部闭合。
同v38全局引理8/8、正反控制4/6gate=true，实际模型3418文件/源码/runtime前后
相同。仍没有新增sqrt整核准入：main使用scalar合同，原IEEE body后件尚未完成。
详见candidate-harness-v38/closure-review.json；保留原C、4316Clang tokens/spec，
也保留独立native32-direct模型资格、后端跳过guard及函数级终止的明确边界。

以下按阶段保留历史经过，其中 v06/v18/v23 等“当前”文字均属于对应历史阶段，
不代表替代上面的最新冻结候选。失败/环境记录不被新版本覆盖。

## 早期 v06 收尾记录

当时收尾候选为 `proof-v06-points.patch`：四个 NEON caller 缺口已定位为
4-lane、2-lane 和最后一项的浮点值关系转移。新增两个小 ghost helper
逐 lane 调用已检查的 point/transport helper；两个新 helper 连同基础
helper 的完整 body 诊断 **45/45**，包括六条实际调用前提和九条 RTE。
同候选全局引理 **6/6**，完整 unit 上下文的 true 控制通过，false 和任意
两个 float 必须同值的错误后件均未证。新调用点的前提、RTE 和 caller
归纳由 `inline-full-v06` 继续完整检查；在最终 raw 产生前不报整核比例。
该 run 的行政预算为 1800 秒，单 goal 仍为 30 秒、1024 MiB。

## 已完成

- `proof-v02.patch` 复用已验收 vlrelu 的 byte-copy 注释、递增写前缀及
  WP 地址/有效性策略，增加三个有真实函数体的点式浮点 helper。
- `float_bits` 的内部合同采用 `same_float(from_repr32(result),x)`。
  这允许原 NaN payload；没有声明 NaN 编码构成双射。sqrt 的公共输出等价
  以及 `f32_sqrt` 的完整 IEEE 中间后件均保留。
- `diagnostics/codec-helper-v02/raw.json` 的 **25/25** 条真实义务通过：
  `float_bits` 10/10、`bits_float` 9/9、三个新 helper 6/6。
  包含 memcpy 的实际调用前提、frame/assigns 和新增断言；这只是局部证据。
- `diagnostics/global-v02/raw.json` 的全部 **6/6** 个显式全局引理通过。
- `source-identity-v02.json`：普通源 token、经原 checker 恢复 assert
  位置后的 Clang 预处理 token（4316 个）以及公共 spec 字节均保持一致。
- `call-closure-v02.json` 记录实际调用闭包。正确的整核诊断使用原 checker
  的 C 级 `-inline-calls test_neon,test_rvv`、语句合同及 remove-inlined 配置。

## 新环境的来源和限制

原 native-v6 的 `wp-share` 及两个 `FloatBits32` 模块未跟踪，当前机器没有
其文件内容；只有 hash 不足以恢复原文件。因此本目录建立**独立版本**
`model-native32-direct`，没有刷新或覆盖任何旧锁。

`restore_native32.py` 从本机既有恢复环境复制源文件，应用四个历史 patch，
并逐一核对原 v6 审计中的 **10894** 个源文件，全部字节一致。独立编译安装
复用本机 opam 依赖，未修改原安装。重建记录在模型目录的
`reconstruction.json`，锁为 `float_model_lock.json`。

该前端已删除通用 pointer-range 注入，保留原生 IEEE 浮点、每次 float
存储的 NaN 编码选择及 float64 **内存 codec 拒绝**。为替代缺失的 checked
Word/Int 模块，share 使用早期直接 native codec：Z3 的 encoder/decoder
映射到 SMT 原生操作，CVC5 的 encoder 保守地保持未解释。没有新增 inverse
公理或把未证 reencode 结论作为模型事实。

`control04` 实际 **34/35**：全部正控制通过，唯一故意 false 的后件未证；
source 输入前后不变。正例覆盖 float/word 解码、memcpy 前提及 frame、加法、
负零和整数字节复制。`float64-rejection01` 按预期报
`Experimental byte codec supports binary32 only`（exit 4）。这些控制用于
回归检查，不是模型一致性定理，也不是对整个内存模型的形式化证明。

`control02`、`control03` 的非 NaN 反编码引理未证，保留原始结果。
`control02` 期间调度脚本发生修改，明确记录 `source_unchanged=false`，
不作为验收证据。当前 sqrt 候选不使用该额外反编码合同或 helper。

另一位 agent 已独立逐 hash 复核：原 v6 的 70 份 share 输入中 67 份相同，
一份 `cfloat.mlw` 改为已说明的 direct codec，另两份模块缺失；见
[share 对照](../f16-round/round-point-native-direct-replay/model-share-delta.json)
及[源文件独立复核](../f16-round/round-point-native-direct-replay/model-independent-review.json)。

## 未采纳的诊断

- `proof-v01.patch` 是初始迁移草稿，还包含未证的额外反编码 helper。
  `proof-v02.patch` 删除此 sqrt 路线不需要的中间承诺，保留真实解码关系。
- `full-v02` 遗漏原 checker 的 C 级展开选项，wrapper 调用后没有功能后件。
  已保留日志并停止（exit -15），释放资源。不能从此 run 推断 wrapper
  实际失败，也没有用它宣称整核进展。
- 正确展开的 `inline-full-v02` 达到 600 秒预算而缺最终 raw；保留实际
  输出，不用 shell 中间绿色计数代替完整报告。其精确公式定位到 NEON
  第 30、59、89、90 行四个值关系断言，v06 针对这些调用点补证。
- `proof-v04-filter.patch` 的小范围诊断达到 180 秒预算，未作整核证据。
  `proof-v05-points.patch` 因策略定义顺序解析失败；v06 将策略引用移动
  到已有定义之后，未改模型或普通 C。
- `proof-v03-special.patch` 保留完整 IEEE 后件，另加 NaN、正负零、负数、
  正无穷四个分支后件；`sqrt-special-v03` 为 **33/38**，五条值关系均未证。
  此版本没有采纳为进展，亦没有删除原后件。

## 更详细的反馈与下一步

早期版本的 `sqrt.c` 二分循环只有索引范围不变量。后续 v25 已检查原实现的
native-double 平方夹逼和 loop variant（完整 native 选择 116/117，仅原 IEEE
后件未证），但这并不建立实数精确性和最终 RNE。尚需完成以下数学桥；
不能仅靠增加 SMT timeout：

1. uint32 符号/指数/尾数分类与 `from_repr32` 解码的对应，包括所有 NaN、
   ±0、负数和正无穷；先在小 helper 中证明，避免整个内存上下文。
2. 搜索不变量：`lo` 候选平方不大于输入，`hi` 候选平方大于输入；退出时
   两候选相邻。binary32 转 double 精确、候选平方最多 48 个有效位，
   相邻候选 midpoint 的平方最多 50 个有效位，也都必须由证明建立。
3. 最后比较 midpoint 平方与输入，并在相等时证明最低位选择恰好对应 RNE。
   特殊输入仍要独立覆盖，不能加 finite/非 NaN 的公开前提。

已查阅的官方资料：

- [Frama-C 33 WP 手册](https://www.frama-c.com/download/frama-c-wp-manual.pdf)
  的 §2.4.9–10 支持 `-wp-print`、`-wp-status`、命名 `probe` 和支持的
  counterexample prover。当前诊断保存实际公式；counterexample model
  只是可能违反某个 VC 的条件，不能直接称为实际 C 反例。
- [Gappa 官方说明](https://gappa.gitlabpages.inria.fr/gappa/tools.html)
  给出 Why3/Rocq 接入及精度、舍入和区间证明方法。
  当前 native IEEE SMT driver 没有经过 Gappa 转换资格审计，不能换 prover
  名字就宣布获得同模型证明。
- [Flocq.Calc.Sqrt](https://flocq.gitlabpages.inria.fr/flocq/html/Flocq.Calc.Sqrt.html)
  的 `Fsqrt_core_correct` / `Fsqrt_correct` 展示了先证明夹逼位置、再建立
  rounded sqrt 的分解方法。可为算法桥设计提供参考；本轮未运行 Coq/Rocq，
  没有把这些外部定理当作当前 C 程序的已证结论。

每个 solver 的上限为 30 秒、1024 MiB；并行诊断固定有限线程及整次预算。
这份目录不修改 verified manifest，由主 agent 独立审查后决定后续冻结与重放。

## 后续标量分解（2026-10-20，独立模型诊断）

`proof-v08-classify.patch` 把 word→IEEE 类别桥拆成有 body 的 ghost helper。
`classify-bodies-v08/raw.json` 为 **22/22**，包括 mask/mod 的 `Wp.modmask`
分解、正负编码区间中的 zero/sign/NaN/Inf 等价，以及每一个分类 assert。
`proof-v09-special.patch` 再以 `Wp.bittestrange` 处理最高符号位。
`sqrt-special-v09/raw.json` 为 **84/85**；原始完整 `sqrt_ieee_value` 保留且
尚未证明，新增 NaN、±0、负数、正无穷四类结果后置条件均通过。
所有新增 call precondition、body、frame、RTE 都在此局部选择中检查。

`proof-v10-double.patch` 使用 WP 自带 `\mul_double`、`\lt_double` 等 typed
native-F64 运算，不增加 driver 或模型定律。`double-bodies-v10/raw.json`
**8/8**：same-float 转 double 的相等、平方一致、平方非 NaN，以及正有限
binary32 输入严格小于 2^64 的 double 平方。F64 只作标量寄存器运算，
不触发当前模型明确拒绝的 F64 内存 codec。

`proof-v11-bracket.patch` 在原二分循环上增加 native-F64 平方上下界。
`bracket-v11/raw.json` **3/4**：两个 established 和下界 preserved 已过，
上界 preserved 的 solver 达内存上限。`proof-v12-square.patch` 增加
candidate 的已检查非 NaN / 平方一致 helper，`square-helper-v12/raw.json`
**4/4**；包含此 helper call 的整个标量局部结果尚待 `sqrt-bracket-v12` 完成。
这些夹逼条件只涉及机器 double 运算，仍不建立平方的实数精确性、相邻浮点
midpoint 位置或最终 ties-to-even 对完整 IEEE sqrt 的关系。

`source-identity-v09.json`、`-v10.json`、`-v11.json` 分别核对每份候选的
原始 C tokens、恢复原 assert 行号后的 Clang 预处理 tokens：均与冻结输入
**4316 tokens** 相同，公开 spec bytes 相同。局部通过率不能充作整个 kernel
准入结果；原完整 IEEE 后置仍是未关闭的算法义务。

## 完整作用域首轮与稳定候选

`inline-full-v06/raw.json` 终于产生完整报告：**471/486**，1197.2 秒，
没有行政超时，输入前后 hash 不变。选择包括 `equivalent`、全部 shim 的
transitive body 及当时新增的全部 ghost helper。另行检查 globals 6/6。
这是新独立模型下的诊断，不能把它与历史 459/476 相减，解释为同模型净关闭。
15 个 pending 分为：完整 IEEE sqrt 1、vector store body 4、main/caller 10。
后者包括两个本轮 ghost C 参数偏移重算产生的来源前提；它们后来在 v18 关闭。

`proof-v18-stable.patch` 是当前简单稳定候选：保留 v09 特殊值证明，NEON
4lane/2lane helper 参数改为实际已加载指针 `input-4` / `input`，最后的
point helper 使用 `input[0]` / `input[2]`。这避免 ghost C 重新计算 size_t
偏移产生的整数转换，并保留原始算法义务。没有加入机器平方夹逼实验。
`caller-pre-v18/raw.json` **8/8**（127.447 秒）：四个原调用方结果断言及
四个对应来源前提同轮全过。v16/v17 额外 read/sep/frame 三个 cuts 也已分别
得到 11/11，但 v18 无需这些额外 cuts，因而优先保留 v18。

v18 的 `global-v18-all/raw.json` **6/6**；`context-controls-v18/raw.json`
**4/6** 是预期 gate：true 的 ensures/assigns 成功，false 和任意两个 float
同值的 ensures 均未证明。`global-v18` 是一次加了 `-wp-fct equivalent`
导致没有选择到 global lemma 的 0-goal 诊断，不作证据。
`source-identity-v18.json` 核对冻结源码所有 tokens 和 spec：4316 tokens
完全一致。v18 仍没有整核通过结论，也未修改 verified manifest。

`proof-v19-maincuts.patch` 开始用显式的旧状态点值、size_t 不回绕等已检查
中间断言补 main 的最后 store / harness 目标；其局部检查尚未结束，不能替代
v18 或掩盖新增 cut 前件。`proof-v20-codecpoint.patch` 先证明有真实 body 的
non-NaN decode(encode(x)) helper，`codec-point-v20/raw.json` **2/2**。
`proof-v21-codeclemma.patch` 把同式写成明确 `lemma`，**不是 axiomatic/axiom**：
`global-v21-all/raw.json` **7/7**，新增 lemma 被现有原生 Z3 在 17 ms 内证明。
模型/driver/lock 完全不变。该 lemma 对 NaN 不作逆关系承诺；加载此已检查
lemma 的完整 unit 正反控制和四个 store body 正在独立检查。

## 冻结推荐包 v23 与独立重放入口

推荐包是 `candidate/proof.patch` 和 `candidate/input-lock.json`，来源为
**v18 稳定 caller/特殊值 + v22 两条已证明 codec lemma**。lemma 移入原
include guard；移除 v19 未闭合 main cuts 和未使用的 reencode ghost helper。
公开 spec、普通 C 实现以及模型/driver 均未改。v22 的完整 store 选择已得到
**48/48**，93.174 秒；独立 global 为 **8/8**，全 unit true/false/任意两个
float 同值的控制符合预期。`store-closure-v22-review.json` 精确列出相较于
v06 新关闭的四条原 store body VC，且记录全部 3418 模型文件 posthash 不变。
该局部进展不是整个 sqrt kernel 的准入。

可从当前仓库跟踪的冻结输入重建，不依赖旧临时 annotated 目录：

```sh
python3 experiments/kernel-wave3/sqrt/prepare_candidate.py --name my-v23
python3 experiments/kernel-wave3/sqrt/run_candidate.py --build my-v23 --name my-stores --scope stores --budget 600 --par 16
python3 experiments/kernel-wave3/sqrt/run_candidate.py --build my-v23 --name my-globals --scope globals --budget 180 --par 8
python3 experiments/kernel-wave3/sqrt/run_candidate.py --build my-v23 --name my-controls --scope controls --budget 180 --par 8
```

`prepare_candidate.py` 先核对旧 frozen.json 及其中每个文件 hash，以零 fuzz
应用最终 patch，再精确核对 annotated hashes、普通 C tokens、4316 个 Clang
预处理 tokens、公开 spec bytes，拒绝 unchecked axioms / ghost prototypes。
最终 patch 已实际成功重建为 `.build/candidates/release-v23b/`，此处
`guard.json` 是源等同证据。case 中旧 model metadata 也按冻结字节复制，
它们仅作为原输入元数据保存；实际 Frama-C 命令明确使用新的
`model-native32-direct`，没有使用旧 metadata 配置来证明。

`run_candidate.py` 拒绝覆盖同名记录，固定每 VC 30 秒/1024 MiB、关闭 cache，
保存精确 argv、源输入/runner/lock 前后 hash 和全部 raw goals。其 lock hash
核对不等于检查 lock 中所有文件；root 独立复验另行逐项核对 3418 个模型
文件前后 hashes。runner 的行政超时可能留下短暂子进程，当前有限 runs 后
应改为杀整个 process group；正在运行时不得修改 runner。当前 sandbox 若
直接 Python 启动导致 bwrap NETLINK 环境错误，需要用已批准的外层 bwrap
启动同一脚本；环境失败记录不作为 proof 失败。

root 使用 `audit/sqrt-independent/replay.py` 从新 build 独立复验 v23 的
48 store + 8 globals + controls。我仅在同一 v23 输入上检查 caller 和 helper，
不以不同快照的局部计数相加产生虚构整核比例。后续 IEEE 算法关系仍未证明。

`main-cuts-v19/raw.json` 完整产生 **8/11**，344.151 秒，明确 pending 为
旧状态 left 点值、harness 总值、最后 scalar store 值三个断言；因此这组
cuts 未放入推荐候选。`scalar-and-helpers-v22/raw.json` 为 **163/164**，
唯一 pending 是原完整 `sqrt_ieee_value`；新的分类、codecs、helper body、
全部相关 call preconditions、frame、RTE 均通过。推荐 v23 删除一个未使用
reencode helper，同样作用域正在核对，不能直接沿用 v22 总数。


推荐 v23 同一输入的最终局部闭包已完成：`candidate-v23-callers-bwrap`
**8/8**（140.261 秒）；`caller-support-v23` **7/7**（5.88 秒），覆盖上述
8-item 选择中未包含的 read/value/low 前提；`caller-rte-v23` **11/11**
（147.247 秒）覆盖 equivalent 所有 RTE；`candidate-v23-helpers-bwrap`
**161/162**（51.716 秒），唯一未证是原完整 `sqrt_ieee_value`。
root 从独立重建目录复验同一 candidate 的 store **48/48**（102.548 秒）、
global **8/8**（5.13 秒）、controls 预期 **4/6**，模型 3418 文件前后 hash
全部相同，详见 `../audit/sqrt-independent/results.json`。这些独立选择重叠，
不将通过数相加或声称整核已通过。原 main 剩余义务仍需完整 canonical 重放。

`run_candidate_v2.py` 是下一轮 runner：实际读取 lock 中每个模型文件并在
前后逐项核对；行政超时终止新 process group，避免只杀 launcher 后留下
Frama-C / solver。当前旧 run 未被改动，新 runner 仅经过 py_compile，
没有为更换管理脚本而盲目重跑已通过 scope。受限 sandbox 可用外层已批准
bwrap 启动 v2，并传 `--already-in-bwrap`，保存外层调用记录。


v23 原 main 选中诊断已完整结束，`main-recommended-v23/raw.json` **0/3**，
375.271 秒，exit 0、source unchanged；三条 pending 为
`equivalent_assert_sqrt_harness_all`、`equivalent_assert_sqrt_last_value`、
`equivalent_call_proof_sqrt_join_requires_sqrt_join_left`。这不是环境失败。
v24 仅在独立实验快照添加精确 forall 点实例和 checked loop-exit equality
cut/rewrite 策略，对同三个目标做 WP64 / 行政600秒诊断；推荐包 v23 未变。
任何新 cut 都必须有自己的 checked children，不能按目标变绿直接计净关闭。


v24 策略诊断最终 **1/3**（396.865 秒），原 `sqrt_harness_all` 已关闭。
raw 明确 `tactics=1, subgoals=2, proved=2`：整数 equality cut 和重写的两个
children 都已关闭，分别由 Qed、CVC5 完成。其余 `sqrt_last_value` 和
`sqrt_join_left` 仍未关闭。独立小增量保存为 `candidate-main-v24/`；
`prepare_main_candidate.py` 已从冻结输入实际重建并通过原 C/spec guard，
`run_main_candidate.py --scope main` 仅重放成功的单 target，并额外前后核对
lock 中实际模型文件、管理超时 process group。推荐 v23 不被覆盖。

根据用户允许完整待验证程序和内部接口重构的新授权，新增
`algorithm-comparator-v1/` 明确保存一个**实际普通 C 实现变更候选**：
原 scalar sqrt 留在 `original/sqrt.c`，完整可读待验证程序在 `source/`。
搜索循环把原来的同一 bits_float→double 平方比较提取为私有 int comparator；
私有前提 !NaN(x)/word 上界要由实际调用点证明，不是公开域限制。
`comparator-body-v1/raw.json` **36/36**（6.672 秒），覆盖 comparator 实际 body、
其 native helper body/callpre/frame/RTE 和 bits_float body。搜索 loop 的调用
连接正在单独检查；源到源等价和完整 IEEE/RNE 仍未证明，绝不算作冻结原版
kernel 通过。详见该目录 provenance.json / implementation-and-proof.diff。


比较器修改实现 v2 的 checked CASES 策略已使搜索连接 **16/16**
（39.699 秒）：初始界、两条机器平方界保持性、所有私有前提和终止 variant
都通过。保持性两项各 `tactics=1/subgoals=2/proved=2`，CVC5 children 约
0.036 秒。v1 的 comparator/helper body 是36/36；尚不能将跨快照数字相加。
这提示关键是显式分离实际比较结果的两个分支，而不是提高单 solver 内存。

为尝试将方法带回原版，`algorithm-original-case-v1/` 恢复原来的普通 C
平方比较和二分更新，仅保留 ghost/native helper/不变量/策略。源码审查
`source-review.json` 已证原 C tokens、4316 Clang tokens、公开 spec bytes
完全一致；实际原生比较项 B 通过其现有 bits_float decoded relation 定位，
CASES clause 直接复用 B，不构造未注册 native term。目前只做有限机器 loop
连接诊断，不把此机器平方夹逼当作实数精确性或最终 IEEE/RNE 结论。


原实现的机器平方夹逼：独立快照 `algorithm-original-case-v3/source/` 的
`original-native-search-v3` 已 **20/20**（68.620 秒）。这包括两条原生 double
平方界的初始/保持、原整数范围、variant 正性/严格下降，以及所有新增调用前提。
关键策略绑定现有的 `B:!le_f64(mul_f64(A,A),C)`，再对 B 做 checked CASES；
上界保持和 variant 下降各自的两个 children 均闭合。v1/v2 decoder-name
matcher 均未匹配，不把推测的名字映射当作已验证修复。

新增可重建的部分候选 `candidate-native-v25/` 精确保留这21个源文件；
`prepare_native_candidate.py --name NAME` 已实际零 fuzz 重建，并检查原 C
raw tokens、4316 Clang tokens和公开 spec bytes完全相同。proof SHA256为
`ff47eafb717e81dc3cd78287b716164b6f22452c939cc1081ced5f3dd793ddcc`。
`run_native_candidate.py --build NAME --name RUN --scope native` 可复验完整
scalar body和native helpers；此组保留原 `sqrt_ieee_value` 待证，不能称为
完整 sqrt。v25没有合并v24 main策略，不能跨快照相加。

关于实现规格候选的资格审查：当前 WP 的 `ProverWhy3.ml:990–1014` 明确把
递归 logic function 导出为符号加 `Paxiom` 定义式；recursive predicate 同样
处理。完整源码hash/精确行号摘录保存在 `recursive-logic-qualification.json`。
该路径不生成well-foundedness义务，因此本轮不采用未验证递归ACSL定义。
可另研究31层非递归DAG：原始区间宽小于2^31，每次更新至多ceil(width/2)，
但必须实际证明原循环至多31次、提前终止时stutter及机器分支/最终round连接。
这不是任意输入长度的展开，也不是已完成的替代规格；当前优先已可检验的
原native循环夹逼与终止进展，完整IEEE/RNE后件原样保留。


v25最终局部闭包：`original-native-body-v3` **116/117**（70.330 秒），唯一
pending为 `f32_sqrt_ensures_sqrt_ieee_value`。这117项包含上面的20项；所有新增
native helper实际body、前提、frame、RTE均闭合。`original-native-globals-v25`
**8/8**（3.862 秒）；`original-native-controls-v25`为预期 **4/6**（33.635 秒），
false与任意两float同值后件均未证，control_gate=true；两个新runner记录均实际
逐项核对3418模型文件前后全同。完整snapshot/raw对应和未复验scope见
`candidate-native-v25/review.json`。本轮未做整核准入，也未把不同快照结果相加。


v26独立合并候选 `candidate-merged-v26/` 以v25 source为基础，只合入v24实际
闭合的main exit equality/rewrite策略；未匹配的SqrtMainPoint实验策略不合入。
普通C/4316 Clang tokens/公开spec均相同，无新ghost调用/前提，17个strategy名
无重复。proof SHA为
`3ac4e1a9b13b91f64cd4903d907d8034a5275c7be5fcb70c2db7b1c359308a17`。
`prepare_merged_candidate.py --name NAME` 已实际重建；
`run_merged_candidate.py --scope closure` 不过滤property，包含33个selected函数，
覆盖equivalent经两个入口展开后所有30个其余可达body与3个额外helper。
`--scope main`检查完整equivalent函数，另有native/stores/globals/controls作用域。
同一v26 globals为8/8（5.063秒），controls预期4/6（34.849秒），各自3418模型
实际文件前后均相同；不能沿用旧快照的store/native/main数字作整核结论。

可达性诊断 `diagnostics/merged-v26-callgraph/review.json` 来自Clang AST，诊断
副本显式化ghost C，仅作调用范围审查，不是Frama证明。稳定重建入口为
`audit_merged_callgraph.py --name NEW --build NAME`。所有32个有body可达函数中
两个入口被实际WP命令内联，其余30个全在closure选择内，missing=[]。
外部仅model builtin memcpy和标准assert失败路径__assert_fail。

覆盖边界仍明确：原f32_sqrt合同没有独立terminates声明，本轮有loop variant
正性/下降VC，不声称产生独立函数级终止VC。现有inline statement contracts在
neon.c:13/rvv.c:7被WP跳过（cfgAnnot.ml:403–407），不能作为checked合同；展开
body中的实际assert/loop/RTE仍检查。后端不生成alignment/function-pointer-call
RTE guards；本case无间接函数调用，alignment不在已生成RTE范围内。完整IEEE
后件保留，未引入递归logic定义。root正独立复验同一v26 closure/main。


`merged-v26-inventory` 使用none prover正常exit0（205.400秒），源/runner/实际
3418模型文件均前后相同，生成公式完整保存stdout。但WP的none路径不触发
scheduled-result JSON报告，故没有raw.json；不能把它称为unique-ID枚举或从中
计算pending。完整unique覆盖应以同snapshot实际closure的raw记录审计。


v26 root完整闭包已 **541/550**（885.759秒），main **225/233**（864.741秒）。
33个selected函数均出现、550 unique IDs无重复；main233 ID集合精确等于closure
中的equivalent子集，同8pending，另scalar IEEE1，共9unique剩余。
`candidate-merged-v26/closure-audit.json`逐项列实际源位置/属性。不能再沿用早前
仅3目标scope称“只差IEEE”。新有限DAG试验见finite-dag-v2/review.json：78/79、
globals9/9，原C/spec不动、无Rec逻辑；31整数收缩界和单步native summary/stutter
已过，但两层hi-congruence仍pending，未宣称完整实现关系或展开31层。


v27以checked `((size_t)(4*n))/4==n` cut直接关闭原harness:17 frame；两项2/2，
7.297秒，无tactic children（clear fallback未触发）。v28去掉未用clear策略，并
增加有body的动态VL point helper。相同v28 helper+point完整20/20（10.155秒）、
caller7/7（21.243秒）、global8/8（4.070秒）、control预期4/6（33.694秒），每组
实际3418模型文件及输入前后same。caller7项包含该helper所有4个实际新前提、
原RVV值transport断言、count cut和left frame，因此两个旧目标有闭合局部依赖。
详见candidate-vl-v28/review.json；未重复整核，也不从v26总数减2作新全量结论。


v29–v34把尾部旧值传递与checked prefix_extend helper实际连接，并定位WP匹配名
必须采用Bytes load的 `repr_decode32` 和driver逻辑名 `fp_sqrt32`；不能仅从Why3
打印链接名猜WP符号。v34同快照目标32项最终29/32，helper22/22/global8/8/
controls4/6，恰剩3个NEON全称断言。v35精确点实例关闭外层NEON结果，v36仅
放宽guard matcher仍0/2；v37 checked切分内存alias分支后两项2/2。v37随后
完整equivalent244/245，显示原v24 harness matcher因countcut后copy长度改为4*K
而失配，不能按小范围32项推断完整主目标。v38修复实际形状，单target1/1、
一个checked equality cut的2children全证；root正在fresh同snapshot完整35函数闭包，
旧v37与新v38数字不相加。各版本proof、失败记录、sourceguard、actual select/H和
3418实际模型前后hash均保存，当前freeze入口见页首。

独立的有限DAG成本小原型现冻结为 [finite-dag-v3](finite-dag-v3/README.zh-CN.md)：
同一快照完整body **86/86**（10.882秒）、global **9/9**、controls预期 **4/6**。
透明DagFpBox的私有nonNaN helper在真实ghost `if(x==x)`分支检查调用前提，NaN
路径保留原hi/lo后件，原v2唯一hi-congruence已闭合；全21份source byte与v2同，
prototype普通C tokens相同。旧assigns因新checked call拆normal/exit并全证。
这只连接两个实际native C步骤和两次执行的等值caller，以及独立整数31-width
skeleton；仍没有原FP循环→完整31层摘要、midpoint或完整IEEE桥，原kernel净关闭0。
不生成递归定义公理，不将有限原型当作完整f32_sqrt证明。


有限成本路线追加 [finite-dag-v4](finite-dag-v4/README.zh-CN.md)：四个真实native
C step调用和有限无环四层摘要、两次真实四步执行caller，在同一snapshot完整
**128/128**（9.24秒）、global9/9、controls预期4/6。全部原v3的86目标仍在当前raw，
新42项actual body/callpre/frame/termination/RTE全闭。四步native的两份保留SMT
合计57016 bytes，对比同run两步43864 bytes；四层congruence合计56904 bytes，
两层55856 bytes。仅报告retained initial queries/单次测量，不据此断言31层成本。
本轮未展开31层、未建立原FP loop/最终midpoint/IEEE对应，原kernel净关闭0。


v38 root fresh完整闭包的后续审计已完成：34个可达定义函数中test_neon/test_rvv
实际内联，其余32个全在scope；另3个extra helper也已检查，35函数全部在582项
raw出现。新增VL/prefix真实前提9/9，新helper20/20（point原body另2/2），生成
callpre70/70、assert RTE44/44、loop variant42/42、assigns类150/150。
同source另查global8/8，controls预期4/6。当前完整snapshot确实仅原IEEE后件1项
未证明；这个结论来自完整scope原始raw，不能沿用此前selected3/32的推断。


有限成本路线现有 [finite-dag-v7](finite-dag-v7/README.zh-CN.md) 八层164/164，及 [finite-dag-v14](finite-dag-v14/README.zh-CN.md) 十六层同源完整209/209(205.159s)、globals9/9、controls gate通过。v14最后NaN组合关系的单目标TIP实际1/1(1.482s)，三精确instance+unfold+两checked Rewrite后Qed。其20体/11可达定义均覆盖；新原kernel义务净关闭0，原while对应/实际31-width/最终RNE/IEEE仍未证。失败v8..v13全部保留；下一31层只准备有限16+8+4+2+1真实guarded调用的预览。


[finite-dag-v19](finite-dag-v19/README.zh-CN.md) 将真实31层body、width=1、NaN输出形状和两次真实执行的结果关系合入同snapshot，272/272(203.728s)+globals9/9+controls gate。原普通C784 tokens/DAG定义/21份source与v18相同；私有ghost接口改为接收实际a/b字段，6新增caller前件全部同scope关闭。旧v18纯逻辑hi31空体辅助定理259/260保留，未称它已证。此为私有common-implementation原型闭包；原while/finalRNE/IEEE仍未证，原kernel新准入0。
