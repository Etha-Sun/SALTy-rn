# QCP-B1：按值结构体实参加 `where v=&x` 时，被调函数 Require 的原子在调用后没有被消耗，VC 左端出现同地址重复，导致空真

> 编号 B1 由监督者 2026-11-08 分配（见 `build/e2e3-workers-20261106/COMMON-RULES.zh-CN.md` 的 B1 一节），本记录补写于 2026-11-09。下文路径以 `W=build/e2e3-workers-20261106` 为前缀。

- **版本：** QCP 2.1.4。
- **类别：** **可靠性（soundness）**。受影响的 VC 可以证出错误结论，这类 VC 不能当证据。

## 现象

被调函数有按值结构体形参 `V v`，调用处必须写 `/*@ where v=&vy */`，不写时 QCP 报 `with variable not instantiated`。QCP 把 `v` 绑定到 `&vy`、实例化被调 Require，但调用后**没有从状态里扣掉这些 Require 原子**，接着又把 Ensure 的原子加进去。结果是调用后的 LHS 在同一地址上出现两个 `|->`，或者 `|->` 与 `|->_` 并存。这样的 LHS 在 Coq 里可证 `False`，此后的 VC 全部空真。

W18 的复现（`$W/w18-qcp-byvalue-audit/work/repro/b1/c2_heap_undef.c`，16 行）：被调 `f(int* p, V v)` 的 Require 为 `undef_data_at(p,int) * store(&(v.s0),..) * store(&(v.s1),..)`，Ensure 为 `store(p,int,x0)`。调用 `f(output, vy) /*@ where v=&vy */;` 之后，LHS 里同时有 `output_pre |-> x0` 和 `output_pre |->_`。

另外几种表现（均见 W18 REPORT 第 1 节的表）：

- Require 含 `store(p,z)`（`c2c_heap_store.c`）：同一地址上同时出现 `|-> x0` 和 `|-> z`。
- Ensure 重述按值参数的字段（`c1b_pure_restate.c`）：字段原子出现两份。
- 连续调用两次（`c1e_pure_restate_twice.c`、`c2f_heap_undef_twice.c`）：第二次调用报 `Prefill Evaluation failed: Find error in Precondition for function call`。W04 早先看到的“结构体被调用消耗，第二次调用失败”（`$W/w04-e3-s8rmax/work/dev/neon/bugs/struct_param_not_returned.c`）就是这种表现。W18 判断它与 W13 看到的“陈旧残留”是同一机制。
- 赋值形式 `vy = h(output, vy)`，且 Require 含堆原子（`c3d_assign_back_heap.c`）：报 `cannot establish the memory requirements for record assignment`，残余里有 `dup_data_at_error(output_pre)`。

## 触发条件 / 最小复现

W18 根据观察总结的触发条件（W18 称之为充要，但只是根据 20 个用例归纳，没有证明）：被调函数有按值结构体形参，并且满足以下任一条：
1. Require 含堆原子（`undef_data_at(p,..)` 或 `store(p,..,old)`，其中 p 是指针形参）；
2. Ensure 重述了按值参数的字段。

被调合同如果只有“Require 只含字段、Ensure 只含 `__return` 字段”（PURE），不会触发。指针形参写法（`c4_ptrparam.c`）是干净的。

- 20 个 ≤20 行的复现：`$W/w18-qcp-byvalue-audit/work/repro/b1/*.c`，每个都有对应的 `*.qcp.log`；LHS 原子摘录在 `atoms.txt`；运行脚本 `repro/b1/run.sh`。
- **错误后条件被证出：** 复现 `repro/b1/c2x_false_post.c` 的 caller Ensure 是错误的 `store(output,int,x0 + 5)`；证明在 `c2x_false_post_proof.v`，脚本 `repro/b1/false_post.sh`。W18 报告 coqc rc=0，`Print Assumptions` 只有 `functional_extensionality_dep`。用到的引理是 `StoreAux` 里的 `store_int_undef_store_int` 和 `dup_undef_store_int`。（本次整理没有重跑。）
- W13 独立复现：`$W/w13-e3-vtanh/work/blockers/neon-byvalue-store/repro.c`、`run.sh`、`qcp.log`，说明见同目录的 `RULE-DRAFT.zh-CN.md`。W18 在 `repro/r0/` 重跑了它。

## 影响

- **可靠性：** 受影响的 VC 空真，可以证出任意结论（c2x 已实际证出一个错误后条件）。
- **实际影响范围（W18 审计结果）：** 已批准的 E3-33（W04）、E3-22（W02），以及 W17、W09 x86、W06、W08、W07 的最终包，扫描结果都是 0 条重复，被调合同全部为 PURE，不受影响。受影响的只有当时未批准的 W13、W14、W15 开发树（`xnn_storeu_f32`、`xnn_store_tail_f32`、`load_tail_reduce_minmax_f32`）。其中 W14 的 `$W/w14-e3-f32rmax/work/dev/coq/RmaxNeon/kernel_goal.v:2187` 里，`return_wit_1` 的 LHS 有两份 `output`，是一条空真 VC。这些开发树都没有拿这些 VC 得出 Qed 结论。
- **负对照：** W18 对 E3-33、E3-22 做了错误规格的负对照，原证明全部被拒绝（W18 REPORT 第 5 节）。

## 绕法

- 写堆的被调函数一律改用指针形参。规则工具的 X-C 出参化：x86 从 v1.10 起；NEON 从 v1.12 起（`tools/rvv_ptr_lower/config-neon-xc.json`），并配合 R38 删除死的按值原型。见 `tools/rvv_ptr_lower/README.zh-CN.md` 的 v1.12 一节。
- 门禁：交包前用 `$W/w18-qcp-byvalue-audit/work/tools/scan_goal.py` 扫描全部 goal 文件，要求 0 重复。W15 的结果：828 VC、0 重复，日志 `$W/w15-e3-vcopysign/work/runs/f7/logs/scan_goal.log`。
- 扫描器的限度：只比较文本规范化后相同的地址表达式，不展开数组谓词和用户谓词。所以“0 重复”只排除了 B1 的特征形态，不等于没有任何资源重叠（W18 REPORT 第 4 节）。

## 发现者

- 最早的线索：W04（`dev/neon/bugs/README.md`，记为“被消耗”）和 W13（`blockers/neon-byvalue-store/`，记为“陈旧残留”）。
- 监督者 2026-11-08 命名为 B1。
- W18 做了刻画和审计：`$W/w18-qcp-byvalue-audit/work/REPORT.md`。

## 状态

已刻画，已用 X-C 绕开，并有扫描门禁。**未向 QCP 作者报告**（用户的规定：不对外报告）。W18 建议的上游报告材料是 `c2_heap_undef.c` 和 `c1b_pure_restate.c`。
