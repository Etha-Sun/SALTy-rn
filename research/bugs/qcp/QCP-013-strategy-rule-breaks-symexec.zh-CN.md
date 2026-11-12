# QCP-013：加入一条健全的策略规则（W07 的规则 21）后，`compare_outputs` 的符号执行失败

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。

- **版本：** QCP 2.1.4。
- **类别：** **完备性/可用性**。策略只起提示作用，不改规格；问题在于多加一条提示反而让本来能完成的符号执行失败。**这是否算 QCP 缺陷还没有定论**，也可能是策略写法或优先级设计的问题。

## 现象

W07 bridge 单元中的比较器 `compare_outputs`，在使用完整策略集时报：

```
fatal error: Symbolic execution failed: the return proof obligation at line 98 became inconsistent after solving. The generated postcondition contradicts the current path condition; check the asserted fact, return value, or branch condition. in run/build/PreluBridge/flat.c:98:13
```

（`$W/w07-e2-qs8vprelu/work/logs/sv_*.log`，有 4 个变体报这一条）

规则 21（`$W/w07-e2-qs8vprelu/work/proof/c/PreluAvx/avx_char.strategies` 第 80 行起）：

```
id : 21
priority : core(1)
left : CharArray::full(?p, ?n, ?l) at 0
right : store(?q, char, ?v) at 1
check : infer(p <= q); infer(q + 1 <= p + n);
action : left_erase(0); left_add(CharArray::full(p, q - p, ...)); left_add(store(q, char, l[q - p])); left_add(CharArray::full(q + 1, ...));
```

它把字节数组在 q 处拆成三段。这条规则有 Coq 证明（`proof/coq/PreluAvx/avx_char_strategy_proof.v`）。

## 触发条件 / 最小复现

W07 用 `dev/sv.py` 和 `dev/svrun.sh` 对规则做了二分（日志 `logs/sv_V1.log` 到 `sv_V8.log`）：

- 去掉规则 21 能通过；去掉 21+22 能通过；去掉 20+21+22 能通过。
- 只去掉 19、只去掉 20、只去掉 22、去掉 18+19，都失败。

W07 的结论：规则 21 单独导致失败（W07 REPORT 第 71 行）。至于 QCP 为什么在应用规则 21 后得出“返回义务不一致”，根因没有分析。没有与 kernel 无关的最小复现。

## 影响

单元无法生成 VC，没有误报风险。不过，如果 QCP 在某些策略组合下会把可行路径误判为不一致，就值得进一步研究，**目前没有证据表明发生了这种情况**。

## 绕法

bridge 单元使用一个单独的、不含规则 21 的策略集：`proof/c/PreluBridge/avx_char.strategies`，配套 `proof/coq/PreluBridge/avx_char_strategy_proof.v`，命名空间 `PreluBrStrat`。AVX2 单元仍使用完整策略集。不需要规则工具。

## 发现者

W07（qs8-vprelu）：`$W/w07-e2-qs8vprelu/work/REPORT.md` 第 71、109 行。

## 状态

已绕开，根因未定位。**未向 QCP 作者报告。**
