# sqrt v38 冻结的最后 harness 修复

proof SHA256：`9c41c8b3e884b09375b506377cb2ed2d181bc1f956dba8b92b50609a85c94cfa`。原普通 C、4316 Clang tokens、公开 spec 与独立模型均不变；精确 guard 和 runtime hashes 见 `freeze.json`。

v37 完整 equivalent 结果244/245，唯一失败 `sqrt_harness_all`。原 count cut 已令 goal 中 memcpy 长度成为 `4*K`，旧 v24 策略仍只匹配 `4*(to_uint64(4*K)/4)`，没有触发。v38 仅适配该策略形状并加入同目标的精确双load点实例 fallback，未增加 C、helper、lemma 或 callpre。

`harness-actual-v38` 正式1/1（31.86秒），1个Wp.cut、2个checked children全闭合：K==total由Qed证明，后续Assume由CVC5 6.62秒证明。rewrite和点实例fallback均未执行，不能把它们写成已验证策略步骤。实际session、raw、model3418前后hash完整记录在review。v37失败记录保留，不能把244和1跨版本拼为完整通过。

在 sqrt 目录执行 `python3 prepare_harness_candidate.py --name root-v38-unique`；外层bwrap内执行 `python3 run_harness_candidate.py --already-in-bwrap --build root-v38-unique --name root-v38-harness-unique --scope harness --budget 300 --par 16`。同一新build可用新name检查 `controls` / `globals` / `new-helpers`，然后以 `--scope closure --budget 1800 --par 128` 完整核查35个函数。每solver仍30秒/1024MiB，超行政预算杀整个进程组。

根代理负责fresh重建后的完整35函数复查；本候选尚无完整整核结果。原scalar `sqrt_ieee_value` 后件保留且仍需证明。后端声明跳过的alignment/indirect-call RTE和inline statement contracts不能当作已检查；独立模型也不能冒称原始v6同一share资格。
