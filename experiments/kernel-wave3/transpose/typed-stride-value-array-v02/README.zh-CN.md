这是单value-preserved VC的独立调度诊断，不是完整kernel或正式准入候选。

v01实际raw保持unknown：4叶只有3条CVC5结果；第四Same/Same已被官方引擎化简为true，却因trivial resolve短路未登记Qed，统计空results为NoResult。详见v01/array-review.json，未手改原raw/engine。

本版保留第一次Array的完整Same/Diff两支，只在Diff支执行第二次Array。Same支直接展开shift并实际调用SMT，避免多余trivial子叶。源码、private合同、公开spec/domain、shim和模型均同v01，只有harness中的证明策略不同。无新cut/lemma/假设。

preview01是无SMT预览，3子目标/25tactics，非证明。正式命令：

    python3 experiments/kernel-wave3/transpose/typed-stride-value-array-v02/run.py check array01

180秒总预算、WP32、每solver30秒/1024MiB、depth64。只尝试单value目标；伴生5项invariant的none不表示失败。结果不能与其他snapshot计数相加，仍需单一冻结candidate的控制和完整5callee body36项关闭，才能连接下一11条caller pre。
