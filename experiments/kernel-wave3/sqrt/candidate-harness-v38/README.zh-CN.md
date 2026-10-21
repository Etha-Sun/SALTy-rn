# sqrt v38 冻结的最后 harness 修复

proof SHA256：`9c41c8b3e884b09375b506377cb2ed2d181bc1f956dba8b92b50609a85c94cfa`。原普通 C、4316 Clang tokens、公开 spec 与独立模型均不变；精确 guard 和 runtime hashes 见 `freeze.json`。

v37 完整 equivalent 结果244/245，唯一失败 `sqrt_harness_all`。原 count cut 已令 goal 中 memcpy 长度成为 `4*K`，旧 v24 策略仍只匹配 `4*(to_uint64(4*K)/4)`，没有触发。v38 仅适配该策略形状并加入同目标的精确双load点实例 fallback，未增加 C、helper、lemma 或 callpre。

`harness-actual-v38` 正式1/1（31.86秒），1个Wp.cut、2个checked children全闭合：K==total由Qed证明，后续Assume由CVC5 6.62秒证明。rewrite和点实例fallback均未执行，不能把它们写成已验证策略步骤。实际session、raw、model3418前后hash完整记录在review。v37失败记录保留，不能把244和1跨版本拼为完整通过。

在 sqrt 目录执行 `python3 prepare_harness_candidate.py --name root-v38-unique`；外层bwrap内执行 `python3 run_harness_candidate.py --already-in-bwrap --build root-v38-unique --name root-v38-harness-unique --scope harness --budget 300 --par 16`。同一新build可用新name检查 `controls` / `globals` / `new-helpers`，然后以 `--scope closure --budget 1800 --par 128` 完整核查35个函数。每solver仍30秒/1024MiB，超行政预算杀整个进程组。

根代理已fresh重建并完整检查35函数：**581/582**（587.084秒），582 unique IDs无重复；equivalent在这同一份完整raw中为**245/245**，唯一pending是原scalar `sqrt_ieee_value`。这份完整结果替代跨版本拼数，仍不是整核准入。后端声明跳过的alignment/indirect-call RTE和inline statement contracts不能当作已检查；独立模型也不能冒称原始v6同一share资格。


完整审计见closure-review.json：Clang+ghost诊断找到34个可达有body函数，2个入口由实际WP命令内联，其余32个全部选择；另外3个额外helper也检查，总35个函数全部在raw出现。未解析/间接call为空，未遗漏可达body；外部仅Clang标准assert失败路径和memcpy模型入口。该调用图只作静态范围诊断，实际证明依据为原annotated源码的582项raw。

所有70条实际callpre、44条生成assert RTE、42条loop variant与150条assigns类VC均通过。新增VL/helper前提4条及prefix_extend前提5条，共9条全部闭合；新helper在同一完整raw中为vl_input18/18、prefix_extend2/2、point2/2。同source/model另查globals8/8（4.547秒）和root controls4/6 gate=true；所有来源映射到同v38源码hash，3418实际模型/源/runtime前后不变。

唯一剩余是f32_sqrt的sqrt_ieee_value后件，raw verdict timeout，不是实际C反例；f32_sqrt其余54/55通过，包括原范围/native平方界和两个loop variant。main245/245仍依赖scalar合同，故不能把公开目标局部闭合升级为无条件整核结论。原f32_sqrt没有独立函数级terminates VC；后端跳过的inlined statement contracts、alignment/indirect-call RTE依旧不能当作已验证。

本C/shim fixture固定LP64、小端、VLEN=128、RVV_CAP=32（shim.h:9,18）；任意合法n不表示任意硬件VLEN，也不等于旧Sail VLEN256环境。
