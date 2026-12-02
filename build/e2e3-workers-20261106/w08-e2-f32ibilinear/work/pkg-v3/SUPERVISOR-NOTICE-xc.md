# 监督者通知（2026-11-07 16:55Z）：x86 表示改为出参形式
- 规则工具 v1.9（R28/R29/R30）已合入仓库 `tools/rvv_ptr_lower`。
- 根据 W10（出参形式整核 633 s CPU，按值形式 1 h 未完成）、W07、W02 的数据，我批准了 X-C：x86 按值向量 intrinsic 调用改写为 `qcpo_f(&out, &a, &b, imm)`，赋值经临时变量 + `qcp_copy_T`，写内存且带按值向量形参的用户函数改为 const 指针形参（R24）。W05 正在实现 v1.10（R30 在 x86 上随之关闭）。
- x86 一侧的合同库请按出参形式准备（`qcpo_*` 和 `qcp_copy_T`，参考 W10 `work/scratch/xp2/`）；在 v1.10 合入前不要用按值形式跑整核 QCP。RVV/HVX 一侧不受影响，继续推进。
- 每个 qcp/coqc 都要 `timeout`（整核最多 1800 s）。
