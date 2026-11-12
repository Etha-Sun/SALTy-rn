# QCP-B2：QCP 2.1.4 的公理 `addr_of_arrow_field_inv` 与其余公理放在一起会推出 False

> 监督者 2026-11-09 发现并机器验证。未对外报告。

- **涉及的公理**：`addr_of_arrow_field_inv`（`CNotation.v:579`）陈述为 `eval_addr_expr (&(x->F)) = eval_addr_expr (&(y->F)) -> x = y`，结论是表达式在语法上相等。
- **推导过程**：
  1. 取 `x = RE_addr_of L`，`y = RE_const (eval_addr_expr x) t`。
  2. 由 `eval_addr` 得到 `y ≡ x`。
  3. 依次用 `LE_arrow_field_congr`、`RE_addr_of_congr`、`eval_addr_expr_congr`，得到两边的地址相等。
  4. 代入 `_inv` 得到 `y = x`，但两者的构造子不同，于是推出 False。
- **证明**：`build/e2e3-workers-20261106/rechecks/axiom-consistency/Inconsistency.v`，定理 `qcp_inv_inconsistent : False`。它的 Print Assumptions 正好列出上述几条公理。
- **对本项目的影响**：没有。所有包的 Print Assumptions 门禁使用 STANDARD 白名单，白名单里没有 `_inv`；对复检日志全文检索，也没有任何包用到它。白名单里已把它标为禁用。
- **另一面**：`Consistency.v` 给出了一个模型，证明白名单里全部 QCP 公理，加上新的 `Hsz : sizeof("__m256i") = 32`，可以同时成立（定理 `model_exists`）。因此它们彼此不矛盾；这一结论相对于 Coq 自身以及它的标准经典公理。
