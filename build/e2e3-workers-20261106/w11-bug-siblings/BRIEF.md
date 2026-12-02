# W11：XNN-003 / XNN-004 的兄弟 kernel 排查

## 背景
- XNN-003（`research/bugs/xnnpack/XNN-003-s8u8-rminmax-rvv-tail-agnostic/`）：s8-rmax 的 RVV 实现累加器合并用了 tail-agnostic 指令，`batch = VLMAX + r` 时尾部 lane 可被写成全 1，结果错误（E3-33 证明时得到反例，修复版 V-006 已证完）。
- XNN-004（`research/bugs/xnnpack/XNN-004-s8-hvx-reduce-float-ub/`）：HVX `xnn_reduce_max_s8` 返回 float，负最大值转 int8 时越界（UB）。

## 任务
1. **XNN-003 兄弟**：`src/s8-rminmax/gen/`、`src/u8-rminmax/gen/` 中所有 RVV kernel（s8/u8 的 rmin、rmax、rminmax，各 u*v 变体），以及 f32/f16 rminmax RVV（对照 XNNPACK f32 模板是否已用 `_tu`）。对每个文件：读源码判断是否有同样的 tail-agnostic 累加；在 QEMU（`rvv_ta_all_1s=true` 一类设置，参考 W04 `w04-e3-s8rmax/work/cex/`）上用 batch = VLMAX + r 构造反例，与 scalar 参考比较。
2. **XNN-004 兄弟**：HVX 的 s8-rmin、s8-rminmax，以及 `src/xnnpack/simd/s8-hvx.h` 里其他返回 float 的 reduce helper。读源码 + UBSan（参考 W03 `w03-hvx-probe/work/`）实测。
3. 每个确认的实例：最小反例、触发条件、受影响的 config 注册行（是否被 XNNPACK 实际选中）、修复建议（与 V-006 / V-007 同款）。
4. **不需要 QCP 证明**；只做源码分析 + 可复现的反例。可选：对一个新确认的 kernel 用修复版复用 W04 的证明包验证修复（有余力再做）。

## 输出
- `work/REPORT.md`：逐文件表格（文件、是否受影响、证据、反例、注册行）。
- 建议的 bug 记录更新（写在报告里，不要改 `research/bugs/`；监督者合并）。**不对外报告。**
