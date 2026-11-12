# QCP-006：外层 do-while 内是带 Inv 的 for、for 后紧跟 `if` 时，符号执行段错误（rc=139）

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。**与 [QCP-004](QCP-004-neon-target-crash.zh-CN.md) 可能同源**，见“与 QCP-004 的关系”。

- **版本：** QCP 2.1.4。
- **类别：** **崩溃**（前端/符号执行），不涉及可靠性：崩溃时不产出 goal 文件。

## 现象

外层 do-while 带 Inv，循环体里有一个带 Inv 的 for，for 之后紧跟 `if`。QCP 在这种结构上直接段错误（rc=139，有时日志显示 `timeout: the monitored command dumped core`），没有可读的错误信息。

## 触发条件 / 最小复现

- W08：`$W/w08-e2-f32ibilinear/work/sse/probe/pK6.c`（18 行；日志 `pK6.log` 停在 `Function \`f\``，没有后续输出）。
- 对照 `pK8.c` 能通过（`pK8.log`：`Successfully finished symbolic execution`）。**注意：** pK8 与 pK6 的差别不止一行 `c = c;`。pK8 还把 `size_t c` 的声明移到了 do 之外，把 `if (c != 0)` 换成了 `if (c < 4) {..} else {..}`（两个分支都有 `n -= 1`）。所以这对样例**不是**单变量对照。
- W26 在真实单元上做了单变量对照（transposec）：
  - SSE 单元不加补丁：rc=139，见 `$W/w26-e3-transposec/work/scratch/real/osse_nm2/qcp.log` 和 `scratch/real/osse_nm4/qcp.log`。
  - 只在 for 的 `}` 与 `if (bh != 0)` 之间插入 `bh = bh;`：通过，见 `scratch/real/osse3/qcp.log`。
  - NEON 诊断单元同样：不加补丁 `oneon_nm4/qcp.log` 为 rc=139，加补丁 `oneon3/qcp.log` 通过。

## 影响

崩溃，阻塞 VC 生成，没有误报风险。W26 的 SSE 整核在打补丁之前不能生成 goal。

## 绕法

在 for 与 `if` 之间插入一条无操作的自赋值（`bh = bh;` 或 `c = c;`）。这条改写**不由规则工具完成**，走 COMMON-RULES 的人工审核兼容改写流程：

- 补丁和等价论证：`$W/w26-e3-transposec/work/manual-rewrites/01-02-bh-selfassign.md`（`01-neon-bh-selfassign.patch`、`02-sse-bh-selfassign.patch`）。宿主差分 56414 例，输出逐字节相同。
- 状态：监督者 2026-11-09 18:40Z 预审通过，**用户 2026-11-09 20:40Z 签字批准**（补丁 sha256 见 `build/e2e3-workers-20261106/w26-e3-transposec/work/SUPERVISOR-NOTICE-patch-signed.md`）。
- W08 的最终包改用 X-C 输出形式后，整核符号执行直接成功，没有用到这个补丁（`$W/w08-e2-f32ibilinear/work/REPORT.md` F4）。

## 与 QCP-004 的关系

QCP-004 记录的 NEON 整核 SIGSEGV 是：x32transpose 的 trace 停在外层 do 再次进入之后、处理已经解析过的内层 Inv 的地方。结构上也是“do-while 内有带 Inv 的内层循环”。两者**可能同源，但没有证明**，QCP-004 的根因也尚未定位。另外，W26 指出 [QCP-007](QCP-007-assert-omits-live-locals-segfault.zh-CN.md)（Assert 漏列存活局部变量导致的段错误）也可能是原因之一。W26 没有逐项排除这一点，只是观察到其他条件不变时，加一行自赋值就从崩溃变成通过。

## 发现者

- W08 F4（f32-ibilinear）：`$W/w08-e2-f32ibilinear/work/REPORT.md` 第 43 行。
- W26（x32-transposec）：`$W/w26-e3-transposec/work/REPORT.md` 第 109、191 行，以及 `manual-rewrites/01-02-bh-selfassign.md`。

## 状态

根因未定位；绕法已由用户签字。**未向 QCP 作者报告。**
