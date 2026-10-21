# 8 层非递归实际实现摘要：v7冻结

这是独立私有 C 原型的闭包。实际 `dag_eight_native` 调用两次4层函数；同源完整scope包含2/4/8层全部体、调用前提、frame/RTE/终止及整数width31骨架。原21份source与v6逐字节相同，原kernel/shim/public spec未改。

- `all-balanced-eight01`：164/164，38.839秒，164 unique ID。
- globals9/9；controls4/6，false与任意整数相等保持未证，gate=true。
- 源码、runner和3418份真实model前后逐hash相同。
- 仅比v6新增hi8的checked `Wp.unfold`；内部名`L_dag_hi8`来自实际Qed API符号记录。子目标Qed闭合，没有新增假设/前提。
- Clang诊断调用图包含9个可达定义，全部body在同scope，无未解析/间接调用；pair静态组成16次guarded step调用。诊断调用图本身不是证明。

`freeze.json`锁定可重跑输入，`review.json`含实际状态与scope审计，`cost-review.json`仅统计保留初始SMT导出，不表示峰值AST/RSS或tactic子查询总量。初始hi8 SMT仍可耗30秒，随后checked unfold闭合。

在本目录外层bwrap可写绑定后执行：`python3 run.py --already-in-bwrap --name NEW_RUN --scope all --budget 600 --par 32`；另跑globals/controls。root独立root-all01同样164/164，42.465秒，globals/control独立复验另记，不能冒称已跑。

NaN域保留：FpBox只在检查非NaN分支调用，NaN分支仍须证明原完整后件。未证明原while与有限摘要对应，未接入原最终midpoint/RNE，未证明IEEE sqrt，未新增整核准入。
