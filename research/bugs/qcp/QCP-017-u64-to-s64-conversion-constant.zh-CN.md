# QCP-017：64 位 unsigned 转 signed 时，内部构造 2^64 常量失败

- **版本：** QCP 2.1.4，`--arch=64`。
- **现象：** 把 `unsigned long long` 隐式或显式转换成 `long long`（例如 `ptrdiff_t k = (ptrdiff_t) size_t_value;`）时，QCP 报 `Constant size is too large`，常量是 `0x010000000000000000`（2^64），rc=1，不生成 goal。即使输入范围限定在可以表示的区间内也一样。
- **最小复现：** `build/e1-codex-20261111/c07-argmaxpool/work/pkg/proof/qcp-regression/implicit_wide_cast.c`（5 行），同目录还有 explicit_wide_cast 的复现，以及三个成功的对照用例。
- **影响：** 可用性（前端拒绝合法程序），不涉及可靠性。
- **绕法：** E1 的修复变体把计数改用 `size_t`，避开有符号转换。前提是在可达域上计数不为负，依据是 XNNPACK 的断言。
- **发现者：** E1 c07 argmaxpool 的 Codex worker（2026-11-11）。
- **状态：** 未向 QCP 作者报告。
