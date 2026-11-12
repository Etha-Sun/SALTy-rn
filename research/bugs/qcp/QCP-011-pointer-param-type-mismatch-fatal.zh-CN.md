# QCP-011：原型形参 `const __m256i_u *` 与调用处实参 `(const __m256i *)` 的指针类型不同，QCP 直接报 fatal error

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。

- **版本：** QCP 2.1.4。
- **类别：** **前端限制 / 可用性**（类型检查比 C 严格），不涉及可靠性。

## 现象（W09 的记录）

规则工具 v1.14 在 `qcp_x86_ptr_ops.proto.h` 里把 `qcpo__mm256_loadu_si256` 的形参写成 `const __m256i_u *`，调用处的实参是 `(const __m256i*)`。W09 记录：“QCP 把指针类型不同视为致命错误”（`$W/w09-e2-f32velu/work/REPORT.md` 第 41 行、第 54 行 (b)）。

按 C11 6.5.2.2p2/p7，`__m256i_u` 和 `__m256i` 是不同的类型（前者在 GCC/Clang 里是带 `aligned(1)` 和 `may_alias` 的 typedef）。所以这里的类型不一致在 C 中是否合法，取决于编译器扩展。QCP 拒绝不一定算缺陷，也可能只是比 GCC 严格。**本次整理没有判断哪一种。**

## 触发条件 / 最小复现

**证据未找到：** 本次整理在 W09、W02、W10 的 QCP 日志里都没有找到这条 fatal error 的原文。能找到的只是 W09 自己的门禁检查失败（`$W/w09-e2-f32velu/work/logs/check-override-7.log` 第 4 行：`CHECK FAILED: parameter types differ for qcpo__mm256_loadu_si256: tool ['__m256i*', 'const __m256i_u*'], contract ['__m256i*', 'const __m256i*']`），**这是 W09 的 check.py 报的错，不是 QCP 报的错**。QCP 的报错文本、最小复现都待补。

## 影响

单元无法通过 QCP 前端，没有误报风险。

## 绕法

合同库里改用 `const __m256i *`。W09 的门禁 `gates.audit_x86_contract_library` 只对 `__m256i_u` 与 `__m256i` 这一个别名放宽，这项放宽请监督者确认。W09 建议让规则工具在生成原型时与调用处的类型一致。目前没有对应的工具规则。

## 发现者

W09（f32-velu）：`$W/w09-e2-f32velu/work/REPORT.md` 第 41、54 行。

## 状态

包内已绕开；缺少 QCP 原始报错证据。**未向 QCP 作者报告。**
