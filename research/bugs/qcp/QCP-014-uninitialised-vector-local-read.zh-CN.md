# QCP-014：读取未初始化的向量局部变量时无法继续符号执行（W26 G-T6）

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。

- **版本：** QCP 2.1.4。
- **类别：** **建模限制，严格说不一定是 QCP 的缺陷**。按 QCP 的内存模型，未初始化的局部变量只有 `UndefStructPred`，满足不了要求 `full` 的合同；拒绝在这里是自洽的。之所以记录，一是它阻塞了真实 kernel，二是用析取写合同绕不过去，原因是 [QCP-012](QCP-012-pure-disjunction-in-annotations.zh-CN.md) 第 2 项。

## 现象

XNNPACK 原版 x32-transposec NEON 的尾部，`uint8x16x4_t v` 的 `v.val[3]` 从来没有被赋值，就交给了 `vqtbl4q_u8` 读取。规则工具 R44 把它标量化之后，变成 `uint8x16_t v_3;` 加 `qcpo_vqtbl4q_u8(&vres, &v_0, &v_1, &v_2, &v_3, &vperm)`。合同要求 `UCharArray::full(a3->s,16,T3)`，而调用方只有 `UndefStructPreduint8x16_t(v_3)`。QCP 报：

```
fatal error: Cannot derive the precondition of function qcpo_vqtbl4q_u8 for spec (default) in m_fail.c:99:47
Function call failed because the caller assertion does not entail the callee Require assertion after substituting actual arguments.
```

## 触发条件 / 最小复现

- `$W/w26-e3-transposec/work/scratch/repro_val3/m_fail.c`，日志 `o_fail/qcp.log` 第 29 行。
- 对照 `m_ok.c`（手工插入 `qcpo_vindet_u8x16(&v_3);`）：`o_ok/qcp.log` 中有 `Successfully finished symbolic execution`（本次整理已核对）。

## 影响

真实的 NEON 单元在 R47 落地之前无法完成符号执行，没有误报风险。

## 绕法

规则工具 **R47**（v1.15，`$W/w05-tool-v15/work/rvv_ptr_lower-v115/README.zh-CN.md` 规则表第 62 行和 v1.15 一节）：对“声明时没有初始化、第一次出现就是被读取”的向量局部变量，在声明后插入 `qcpo_vindet_<T>(&v);`。对应的合同是“得到某个任意的长度 16 字节列表”。

- **R47 不是等价改写，而是建模假设**（README v1.15 一节）。按 C11 6.3.2.1p2，源程序的这次读取可能是 UB；R47 假设实现会给出某个值。用 R47 得到的证明，应在 ledger 的“建模假设”一栏写明这一点。
- W26 把这个原版读取单独记为 `[VEKTO-L-候选]`，作为可能的 XNNPACK 代码问题线索，不是等价性反例（W26 REPORT 第 203–209 行）。
- 被拒绝的其他写法见 W26 REPORT 第 167 行：析取合同（只取第一支）；`mixed_full` 加策略（尾部展开 `UndefStructPre` 失败，下游合同全部要改，代价太大）。

## 发现者

W26（x32-transposec）：`$W/w26-e3-transposec/work/REPORT.md` 第 162–176 行（G-T6）。R47 由 W05 在 v1.15 中实现。

## 状态

R47 已实现（v1.15），属于建模假设，需要监督者和用户认可。**未向 QCP 作者报告。**
