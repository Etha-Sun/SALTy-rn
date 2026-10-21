同v04普通C/spec/contracts/model的新proof-only小诊断，针对input allocation建立/保持与load两条实际调用前提共4项。无新cut/helper/precondition。只删1D/2D数据forall、framed及内存chunk约束，保留linked/valid与实际malloc更新，展开shift_uint32，叶显式CVC5/Z3各30秒。特定hint在最后注册，优先于先前callee-wide RteLeaf。

无SMT preview01形成精确4项，36.544秒，14/37/40tactics；vl前提Qed，其余没有solver尝试，不是失败。实际host命令run.py check load01，180秒/WP32/30秒1024MiB/depth64。

本scope尚不构成整个caller/main闭链。完整main01实际83/99、8/11caller，16pending；其他前驱保持债务。run.py中的scope字符串仍保留早期main97/raw99字样，分母由此README及v04/main-review.json明确更正为实际99（含已Valid terminates/exits）；本诊断精确分母为4，不把旧green相加。

正式load01已同snapshot完整4/4、32.783秒，exact IDs、10007项before/current输入锁与3棵真实策略树14/40/37步均独立核对，必要叶全部Valid。evidence/load01与result-review.json持久保存。此4项闭合不等于load整个59节点传递依赖闭合，原图仍11项main pending；完整原kernel未证。
