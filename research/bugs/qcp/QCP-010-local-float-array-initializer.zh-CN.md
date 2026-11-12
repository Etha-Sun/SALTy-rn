# QCP-010：函数内的 float/double 数组（不论有没有初始化式）不被前端接受；`XNN_ALIGN`/`__attribute__` 前缀与初始化式结尾逗号同样不被接受

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。

- **版本：** QCP 2.1.4。
- **类别：** **前端不支持**（fatal error），不涉及可靠性。

## 现象

W09 的探针日志（`$W/w09-e2-f32velu/work/x86/probe/`）：

| 探针 | 第 139 行 | QCP 报错 |
|---|---|---|
| `t3.c` | `const float table[8] = {1e+00f, 9.6960354e-01f, ...};` | `fatal error: Unsupported array initializer element type in t3.c:139:26`（`t3.c.q.log`） |
| `t8.c` | `const float table[2] = {1.0f, 2.0f};` | 同上（`t8.c.q.log`） |
| `t7.c` | `float table[8];`（无初始化式） | `fatal error: Error: unsupported array type in t7.c:139:8`（`t7.c.q.log`） |

W09 的记录还写到：函数内的 int 数组带初始化式可以通过；文件作用域的 `static const float` 数组可以通过（`$W/w09-e2-f32velu/work/x86/RULE-REQUESTS.md` 第 3 条规则草案）。本次整理没有找到 int 对照的日志。

## 触发条件 / 最小复现

- 函数内声明元素类型为 float/double 的数组。复现见上表的探针。
- **`XNN_ALIGN(n)` / `__attribute__((aligned))` 前缀和初始化式的结尾逗号：** W05 记录“QCP 前端也不接受”（`$W/w05-tool-v15/work/REPORT.md` 第 160 行）。本次整理**没有找到**对应的 QCP 报错日志或最小复现（证据未找到），这一条目前只有 W05 的文字记录。
- 在同一 W09 探针目录里，`k2.c` 和 `kflat.c` 报的是 `record initializer: local address not found`，这是 [QCP-004](QCP-004-neon-target-crash.zh-CN.md) 中出现过的同一条报错。两者是否同源未查。

## 影响

整核 VC 无法生成，W09 的 x86 整核证明一度因此阻塞，没有误报风险。

## 绕法

规则工具 **R45**（v1.14，`enable_r45`，`tools/rvv_ptr_lower/README.zh-CN.md` 规则表）：把函数内的 `static const float/double NAME[N] = {字面量};` 移到文件作用域，改名为 `qcp_<函数>_NAME`，同时去掉 `XNN_ALIGN(n)` 和结尾逗号。拒绝条件包括地址逃逸、初始化式不是字面量等。

- **代价：** 去掉 `XNN_ALIGN` 后，对齐前提不再出现在 QCP 模型里（W05 REPORT 第 166、174 行，列为待监督者确认的决定项）。
- 非 float/double 的 static 数组仍由 R17 处理。
- W09 用 v1.14 的原样输出，整包 `check.py` rc=0（`$W/w09-e2-f32velu/work/REPORT.md` 第 4、16 行）。

## 发现者

- W09（f32-velu AVX2）：`$W/w09-e2-f32velu/work/x86/RULE-REQUESTS.md`，以及 REPORT.md 第 54 行 (d)。
- W05 实现 R45 并补充了 ALIGN/逗号的说法：`$W/w05-tool-v15/work/REPORT.md` 第 121、159–160 行。

## 状态

已用 R45 绕开。**未向 QCP 作者报告。**
