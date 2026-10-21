# v14：16层实际C/有限摘要（已冻结完整小闭包）

普通C与v8同样两次真实8层调用，21份source原kernel/shim/public spec不改；prototype剥除ghost/注释后622普通C token与v8相同。NaN域保留。

单目标 `sixteen-hi-tip01` 最终raw **1/1**，1.482秒，6个checked动作后Qed，0 SMT导出：原界lo8 instance、原界hi8 instance、同时展开两侧hi16、外层hi8 instance、重写lo点等式、重写hi点等式。所有新点事实来自实际有体并已检查的通用8层关系，不是假设。

`run_tip.py`只允许该单目标scope，tip/depth32，末叶仍30秒/1024MiB SMT；它不能替代完整闭包。canonical `run.py`保持普通tip/z3/cvc5、depth12、600s。

同源完整 `all-balanced-sixteen01` **209/209**，205.159秒，209 unique ID，无pending。20个选定函数本体全部闭合，所有callpre均过；Clang诊断11可达定义均在scope，无missing/indirect，pair静态组成32个guarded step调用（诊断本身不是证明）。globals9/9(4.28s)，controls4/6(33.916s)，false/任意整数等值保持未证，gate=true。这是同一新snapshot的完整16层闭包，未拼加旧版本计数。全部scope实际3418模型文件前后逐hash、source/runner锁。

v8/v10/v11/v12/v13失败与v9解析拒绝均保留。`Strategy proved`过程日志只说明应用策略成功，必须读最终raw。保留SMT文件可能含tactic子查询，不应叫纯初始export或峰值AST/RSS。

未建立实际31层width=1、原while对应、最终midpoint/RNE与IEEE sqrt桥。未新增整核准入；31层普通C有限摘要预览另存finite-dag-v15，尚未运行其证明。

RTE闭合指WP实际生成项；此后端仍跳过不支持的aligned/valid_function guard。诊断调用图未发现间接函数调用，外部memcpy仍属于既有模型/库边界。
