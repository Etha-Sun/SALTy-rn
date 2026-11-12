# QCP-005：`for` 的裸循环条件（`size_t`、指针）被翻译成按 32 位截断后与 0 比较

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。

- **版本：** QCP 2.1.4。
- **类别：** **语义翻译错误，可能影响可靠性**（理由见“影响”）。

## 现象

`for (; a; )` 中，`a` 为 `size_t`（`unsigned long long`）或指针时，QCP 生成的路径条件是 `signed_last_nbits (a) (32) <> 0`（进入循环体）或 `= 0`（退出），也就是只看低 32 位。按 C 语义，条件应该是 `a != 0`。

`$W/w14-e3-f32rmax/work/dev/q/c/c6.out/c6_goal.v` 第 33 行的前提里有：`(PreH5 : ((signed_last_nbits (a) (32)) <> 0))`。

## 触发条件 / 最小复现

- W14：`$W/w14-e3-f32rmax/work/dev/q/c/c6.c`（`f1`、`f2` 用 `for (a = n - 1; a; )`；`f3` 用 `a != 0` 作对照），运行脚本 `dev/q/c/run.sh`，输出目录 `dev/q/c/c6.out/`。
- W05 的对照实验：`$W/w05-tool-v15/work/qcp1121/`（`c1.c`、`c2.c`、`c3.c`，输出在 `o1`、`o2`、`o3`）。本次整理逐条核对了生成的 goal 文件：
  - `g9`（`size_t`，`for (; a; )`）有截断；`hp`（`const float *`，`for (; a; )`）也有截断。`hp_return_wit_1` 的前提同时含 `n_pre <> 0` 和 `signed_last_nbits (n_pre) (32) = 0`，说明 QCP 认为一个非零指针可以从循环退出。
  - `g8`（`size_t`，`while (a)`）、`g4`（`int`，`while (a)`），以及 `&&`、`!`、`!= 0` 的形式，goal 里都没有截断。
- **说法上的出入：** W14 的报告写成 “`while (a)` / `for(;a;)`”（`$W/w14-e3-f32rmax/work/REPORT-round2-v1.12.1.md` 第 75 行）。但 W05 的实测和上面核对的 goal 都显示 `while (a)` 不截断，只有 `for` 截断。W14 的复现 `c6.c` 本身也只用了 `for`。
- `long` 的 `for (; a; )`（c2.c 的 `h6`）在 goal 里没有截断。另据 `$W/PROOF-GUIDE.zh-CN.md` 的记录，`unsigned long` 在 QCP 里是 32 位。这与 LP64 不同，本条没有展开。

## 影响

- **事实：** 条件 `a != 0` 被换成了 `low32(a) != 0`。这两个条件在 `a` 为非零的 2^32 倍数时结果不同。
- **推断（本次整理所作，未用实例验证）：** 当 `a ≠ 0` 但低 32 位为 0 时，真实程序会进入循环体，QCP 却走退出路径。这样，真实执行的循环体那一步不在任何 VC 的覆盖范围内，所以可能得出不可靠的结论。反过来，退出路径多了一种虚构的状态，可能让本来正确的证明无法完成。目前没有构造出“因此证出错误结论”的实例。
- 本项目中，当时用了手工补丁的 W14 RVV 单元受到影响，已经改用工具输出。

## 绕法

规则工具 **R36**（v1.12.1，`tools/rvv_ptr_lower/README.zh-CN.md` 的规则表，以及 v1.12.1 一节中的“R36 对指针的决定”）：`while`、`for`、`do-while` 中裸的整型或指针条件一律改写为 `e != 0`。对 `while` 和 `do-while` 的改写不是 QCP 需要的，只是为了让输出形态统一。W05 的实现记录在 `$W/w05-tool-v15/work/REPORT.md` 第 10 轮。

## 发现者

- W14（f32-rmax）：`$W/w14-e3-f32rmax/work/REPORT-round2-v1.12.1.md` 中“发现的问题”第 1 条。
- 监督者 2026-11-08 批准为 R35/R36：`$W/w14-e3-f32rmax/work/SUPERVISOR-NOTICE-r35-r36.md`。
- W05 复测并划定范围：`$W/w05-tool-v15/work/REPORT.md` 第 352–354、375 行。

## 状态

已用 R36 绕开，QCP 本身未修。**未向 QCP 作者报告。**
