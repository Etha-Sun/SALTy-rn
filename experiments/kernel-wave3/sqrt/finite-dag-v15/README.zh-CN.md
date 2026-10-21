# v15：31层实际C有限摘要，冻结预览

`dag_thirtyone_native`真实调用16+8+4+2+1，所有下层step均有宽度1时的guard/stutter；不是把31界写成假设。lo24/28/30/31、hi24/28/30/31都是有限无环组合定义，无Rec/axiom。另备真实pair caller和有body的NaN完整congruence候选，均未验证。

原21份kernel/shim/public spec与v14逐字节相同；新函数属于明确分离的私有普通C原型，不声称原while被替换或等价。31层函数合同**没有声称输出width=1**，独立整数width31骨架的结果不能冒充本体连接。

`freeze.json`锁定prototype/run/input；`preview-review.json`记录边界。prover-none符号诊断lo/hi均找到真实目标，读取actual L_dag_lo31/L_dag_hi31，model3418/source/runner前后相同。没有启动31 SMT/tactic证明。Clang诊断静态组成31个guarded step调用；prover-none预览没有WP证明raw，callgraph将所有9个可达体均标为未验证；missing正是尚需同snapshot全scope复验的债务，不是新增可信假设。

下一有界本体诊断：外层bwrap绑定本目录可写，`python3 run.py --already-in-bwrap --name native31-NEW --scope thirtyone-native --budget 600 --par 32`。接着需要`--scope all`（23函数）、globals、controls全部同源重放。单goal仍30s/1024MiB。若加checked展开/instance策略，另建新候选，保留本预览。

原while对应、实际31-width=1、最终midpoint/RNE与完整IEEE sqrt均未证明，未新增整核准入。
