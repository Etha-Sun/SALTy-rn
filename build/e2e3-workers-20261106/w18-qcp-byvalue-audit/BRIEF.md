# W18：QCP 按值结构体实参 + `where v=&x` 的可靠性审计（缺陷 B1）

## 背景
- W13（`w13-e3-vtanh/work/blockers/neon-byvalue-store/`，`README`、`repro.c`、`run.sh`、`qcp.log`）与 W15（`w15-e3-vcopysign/work/REPORT.md` 第 1 节，`dev/q4/`、`dev/mm/T.tail.v`）独立报告：QCP 2.1.4 调用"形参为按值结构体、调用点带 `/*@ where v=&var */`"的函数时，被调函数 Require 的原子在调用后仍留在状态里。若 Require 里有被调函数消耗或改写的资源（如 `undef_data_at(p,float)`），调用后同一地址会同时出现 `|->_` 和 `|->`，VC 左端自相矛盾，后面的 VC 都能空真证明。
- 另一方面，W04（`w04-e3-s8rmax/work/dev/neon/bugs/README.md` 与 `struct_param_not_returned.c`）记录的现象正好相反：按值结构体实参经 `where a=&a` 绑定后，会被调用"消耗"。
- 已批准的 **E3-33**（W04，`w04-e3-s8rmax/work/proof/units/neon/kernel.c`）里有 `xnn_max_s8(vmax0, vt0) /*@ where a=&vmax0,b=&vt0 */` 这样的调用。监督者复检记录在 `rechecks/w04-run03/`，批准记录在 `w04-e3-s8rmax/APPROVAL.json`。

## 任务
1. **把 QCP 的行为说清楚。** 用最小复现（20 行以内，不含 XNNPACK 代码）分别测下面四种情况：
   - 被调函数 Require 只含按值形参的字段（纯函数）；
   - Require 还含堆资源（例如 `undef_data_at` 或 `store` 输出）；
   - Ensure 是否重述形参字段；
   - 调用结果是否赋回同一个变量（`x = f(x)`）。
   每种情况都给出调用后状态中的原子列表（取自生成的 VC 左端），并解释 W04 与 W13 两种现象为什么不矛盾，或者确实矛盾。
2. **对每个已批准或在做的包判断是否受影响。** 范围：
   - W04 E3-33（已批准）；
   - W02 E3-22（`w02-avx-probe`，已有条件批准；W13 认为它用指针形参所以不受影响，请核实）；
   - W03 HVX 探针；
   - W17 当前的 NEON 单元；
   - W14 的 `proof/units/neon/kernel.c.in`；
   - W06/W07/W08/W10 的 RVV 单元，以及 x86 一侧凡用到 `where …=&` 的单元。

   对每个包，列出所有"按值结构体形参 + `where …=&`"的调用点，再到生成的 VC 中检查：左端有没有同一地址的重复 `|->`，或 `|->` 与 `|->_` 并存；有没有哪个证明（自动或人工）用了矛盾前提。
3. **对已批准的 E3-33 做负对照。** 在你自己的工作目录里复制 W04 的包，把规格改成一个错误的结论，按需要改几种（例如结果改成 `zmax(...) + 1`，或者让某个 lane 取错位置），然后用原包的证明脚本重跑（`check.py --jobs 32`，或只重跑受影响的 coqc）。原证明必须失败才算通过；如果错误规格下仍然 Qed，就说明证明是空真的，把具体是哪个 VC、为什么写出来。对 E3-22 做同样的负对照。
4. 不改任何别的 worker 的目录；所有复制、改动、运行都在你自己的 `work/` 里。不修 QCP。不改规则工具（NEON X-C 由 W05 实现）。

## 输出
- `work/REPORT.md`，内容包括：
  - B1 的精确刻画（触发条件表）；
  - 逐包结论：受影响 / 不受影响 / 无法确定，每条都附证据路径；
  - 负对照的运行命令、rc 和日志路径；
  - 对 E3-33、E3-22 批准状态的建议：维持、补证或撤回。
- 最小复现放在 `work/repro/`，每个都配 `run.sh`。

## 资源
QCP/Coq 通过 `/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh` 调用。限额按 COMMON-RULES 执行：并行 `--jobs 32`；每个 coqc 有超时，并且不超过 32 GiB。
