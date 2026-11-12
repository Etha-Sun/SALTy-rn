# QCP-015（合并条目）：使用中的几处坑：注解里的指针偏移按元素缩放、无符号量是没有范围事实的 Z、名字捕获、`lia` 与 div/mod

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。这些问题都不会导致误报，但各 worker 都在上面花过时间。其中有的符合 C 语义，或者属于 Coq 环境的问题，**不一定是 QCP 的缺陷**，逐项标明。

- **版本：** QCP 2.1.4；Coq 为 QCP 自带环境。
- **类别：** 可用性。

## 1. 注解中的 `float*` 偏移按 `sizeof(float)` 缩放

- **现象：** Inv 里写 `o0 + xt_ok(...)`（`o0` 是 `float*`）时，偏移按 4 字节缩放，而 worker 原本要写的是字节偏移（W26 REPORT 第 182 行 (1)、第 193 行 (a)）。
- **定性：** 这与 C 的指针算术语义**一致**，不是缺陷；容易出错是因为项目的内存模型是按字节写的。memory 记录里另有一个同类情况：`__m256i *` 的合同返回 `a0@pre + n` 时按结构体大小缩放，需要在注解里先转成 `(unsigned char *)`（W06）。
- **绕法：** 用幽灵 With 变量 `PO` 写字节地址，或者先转成 `unsigned char *`。

## 2. `size_t`/无符号变量在 QCP 中是 Z，不自动带 `0 <=`

- **现象：** W27 的规格 Require 必须显式写 `0 <= (batch >> 2)`（`$W/w27-e3-vcmul/work/REPORT.md` 第 74 行 C2）。W26 记录：无符号循环变量要在 Inv 里写 `0 <= bh`、`0 <= block_width`，因为“entailment 的纯析取支丢掉了堆里的范围事实”（W26 REPORT 第 193 行 (c)；这是 W26 对原因的推测，没有核对）。
- **定性：** 可用性问题。范围事实没有从类型自动导出。补上 `0 <=` 不会缩小规格，因为无符号类型本来就满足它。
- **相关：** `$W/PROOF-GUIDE.zh-CN.md` 记录 `unsigned long` 在 QCP 中是 32 位，`size_t` 才是 64 位（W04）。这与 LP64 不同，可能是 QCP 的 ABI 假设。本条没有展开，建议另行核实。

## 3. 循环中被修改、但不变式没有提到的变量发生名字捕获（W14）

- **现象：** 循环里被修改、Inv 却没有提到的变量（如 `vl`）发生“幽灵名捕获”（`$W/w14-e3-f32rmax/work/REPORT-round2-v1.12.1.md` 第 76 行）。监督者把它记为 QCP 缺陷（`$W/w14-e3-f32rmax/work/SUPERVISOR-NOTICE-r35-r36.md` “问题 3”）。
- **最小复现：** 证据未找到（REPORT 没有给出复现路径）。具体是什么现象，也只有上面这句话。
- **绕法：** 在不变式里写出 `1 <= vl && vl <= N`。这是加强不变式，不改规格。

## 4. `lia` 不处理 div/mod，`÷` 是 `Z.quot`

- **现象：** 在本环境里，`lia` 不处理 `div`/`mod`，需要逐项补上 `Z.div_mod`、`mod_pos_bound`。对整个上下文做 `Z.to_euclidean_division_equations` 会慢 30 倍。`lia` 也不展开非线性乘积，`ring_simplify; reflexivity` 可以（W26 REPORT 第 193 行 (e)）。goal 里的 `÷` 是 `Z.quot`、`%` 是 `Z.rem`，用 `lia` 之前要换成 `Z.quot_div_nonneg` 等（W09 REPORT 第 54 行 (c)；W06 REPORT 第 59 行）。memory 记录 `vekto-sandbox-quirks.md` 中也有 “lia/div_mod gotcha” 一条。
- **定性：** 主要是 Coq/`lia` 的能力和 QCP 选用 `Z.quot`/`Z.rem` 的打印约定造成的，**不是 QCP 符号执行的缺陷**。
- **绕法：** 证明层引理，不需要规则工具。

## 5. 其他零散记录（未单独立条，出处见括号）

- QCP 的纯算术求解器不处理按位 `&`，位事实要写进 Inv（W26 REPORT 第 111 行）。
- `UCharArray::full` 不带“元素是字节”和 `Zlength` 的事实（W26 REPORT 第 114 行）；数组长度事实要写进 Require（W06）。
- `assert(batch % sizeof(int8_t) == 0)` 中，`Size_of` 保持为符号，假分支无法被排除（`$W/w04-e3-s8rmax/work/dev/neon/bugs/sizeof_symbolic_assert.c`）。

## 发现者

W26、W27、W14、W09、W06、W04，出处见各项。

## 状态

都是包内绕法或证明层引理。**未向 QCP 作者报告。**
