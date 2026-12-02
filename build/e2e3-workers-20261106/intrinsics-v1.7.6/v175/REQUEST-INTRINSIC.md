# c34：v1.7.4 仍缺 NEON reinterpret 合同

2026-11-29。本次替换申请；v1.7.3 的原申请保存在 `evidence/REQUEST-INTRINSIC-v173.md`。此前三项 RVV 申请已由 v1.7.4 补齐。

## 缺项

- 原 intrinsic：`vreinterpretq_u16_s16(int16x8_t)`。
- 规则工具生成名称：`qcpo_vreinterpretq_u16_s16(uint16x8_t *qcp_r, const int16x8_t *a0)`。
- A 原件 `impl/qu8-f32-vcvt.A-neon.c` 的主循环和尾部：把 `vminus_zero_point` 重解释成 unsigned16，再交给 `vaddw_u8`。
- 成功生成的 `dev/lower-neon-pre/neon.normalized.c:66,102` 有两处调用。
- 指定库 `intrinsics-v1.7.4/neon/neon_contracts.h` 未声明这个函数；NeonLib.v 也没有对应具名模型。库提供了反方向 `qcpo_vreinterpretq_s16_u16`，不能用反方向合同冒充。
- 本次对原版两侧生成后的全部 intrinsic/copy 调用重新审计，唯一剩余声明缺项是此项，见 `evidence/intrinsic-audit-v174.json`。

## 建议语义（待统一库审核）

保持全部 8 个 16 位 cell 比特模式；两类型均按无符号 cell 列表表示，结果为输入各元素的 w16（或已有适当范围条件下的原列表）。输入资源保持，输出需独立 undef_full；沿用 UShortArray 的统一形状。

请补具名 Coq 模型、长度引理、指针合同、QCP caller 检查及真实 NEON 指令对模型的比特差分，并发布新清单身份。不在本包私加合同或手工消除这次调用。

## 停止依据

MSG-LIB174 明确要求：“如果 v1.7.4 里仍然缺你需要的合同，写进新的 REQUEST-INTRINSIC 后停下。”已完成库版本切换、工具 vendor、两侧 lowering 和独立原版差分准备；正式证明等待此项补库。A/Bopt 均未修改。
