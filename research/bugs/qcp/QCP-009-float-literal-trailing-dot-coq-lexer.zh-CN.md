# QCP-009：小数点后没有数字的浮点字面量（`0.f`、`-0.f`）被打印成 `(0.)`，Coq 词法器不接受

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。

- **版本：** QCP 2.1.4。
- **类别：** **前端/输出缺陷**（goal 文件无法编译）。**符号没有丢失**，不涉及可靠性。

## 现象

C 源码中的 `0.f`，在 goal 里被打印成 `fp32_of_real (0.)`；`-0.f` 被打印成 `fp32_neg (fp32_of_real (0.))`。`0.` 不是合法的 Coq token，coqc 报 `Lexer: Undefined token`，整个 goal 文件编译失败。对照：`-0.0f` 打印成 `fp32_neg (fp32_of_real (0.0))`，可以编译，值为负零。

摘录（`$W/w15-e3-vcopysign/work/dev/negzero/out/m_goal.v`）：

```
((p_pre) # Float  |-> (fp32_neg ((fp32_of_real (0.)))))     // a = -0.f
**  ((q_pre) # Float  |-> (fp32_neg ((fp32_of_real (0.0)))))  // b = -0.0f
**  ((r_pre) # Float  |-> (fp32_of_real (0.)))              // c = 0.f
```

## 触发条件 / 最小复现

- `$W/w15-e3-vcopysign/work/dev/negzero/m.c`（11 行，`-0.f`、`-0.0f`、`0.f` 各一个），QCP 日志在 `qcp.log`，输出在 `out/`。
- Coq 一侧：`t1.v` / `t1.sh`。真实单元：`real.sh` / `realn.sh`。
- W05 的复现：`$W/w05-tool-v15/work/scratch/r43qcp/`。

## 关于“符号丢失”的更正

W15 最初写的是“`-0.f` 被当成 +0.0”，后来在自己的报告里更正为“符号没有丢”（`$W/w15-e3-vcopysign/work/REPORT.md` 第 73 行）。上面的 goal 摘录支持更正后的说法：`fp32_neg` 还在。**W05 的报告仍保留旧说法**（`$W/w05-tool-v15/work/REPORT.md` 第 157 行“同时丢了符号”），应以 W15 的更正为准。

## 影响

goal 文件无法编译，所以不会产生错误的证明。W15 曾在 `check.py` 里用 `sed` 绕过（G6）。

## 绕法

规则工具 **R43**（v1.14，`tools/rvv_ptr_lower/README.zh-CN.md` 规则表）：主文件中小数点后没有数字的十进制浮点字面量补一个 `0`（`0.f` → `0.0f`、`-0.f` → `-0.0f`、`1.e3f` → `1.0e3f`）。token 的值和类型不变。

W15 换用 v1.14 后，QCP 生成的 goal 与旧版逐字节相同，123 个模块编译 rc=0（W15 REPORT 第 65 行）。

## 发现者

W15（vcopysign）：`$W/w15-e3-vcopysign/work/REPORT.md` 第 73 行（G6）。

## 状态

已用 R43 绕开。**未向 QCP 作者报告。**
