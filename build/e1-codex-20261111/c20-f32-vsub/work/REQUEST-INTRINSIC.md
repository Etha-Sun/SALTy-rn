# 统一库缺项请求：f32 m8 向量减法

日期：2026-11-29。任务：c20-f32-vsub。指定库：`intrinsics-v1.7.3`。

## 所需 intrinsic 与使用位置

- 原始 intrinsic：`__riscv_vfsub_vv_f32m8`。
- 指针化接口：`qcp_p_vfsub_vv_f32m8`。
- 冻结源：`impl/f32-vsub.Bopt-rvv.c:30`（主循环）与 `:46`（尾部）。
- 覆盖 VLEN128/256/512，对应 m8 float32 容量 32/64/128。

## 缺项证据

三个 `rvv/rvv_contracts_vlen{128,256,512}.h` 均仅有 `qcp_p_vfsub_vv_f32m4`（884 行）及 `qcp_p_vfsub_vf_f32m2`，没有 m8 向量减法。`rvv/rvv_ops.json` 与 `rvv/gen_rvv.py` 同样未列出 m8 向量减法。通用模型 `rvv/RvvModel.v:139` 已有 `rv_vfsub_vv_list`。

所有原始 RVV intrinsic 的覆盖检查、输入源身份及相关文件 sha256 见 `intrinsic-audit.json`。其余 RVV intrinsic 和 A 的 7 种 NEON intrinsic 均存在。

## 建议语义（请求，未在包内实现合同）

沿用已批准 m4 减法的通用 list 模型并扩展容量：对 0 <= vl <= N、两个长度 N 的 Z 位模式源向量和未定义目标向量，活动前缀为 `rv_vfsub_vv_list(vl,A,B)`，非活动后缀是任意长度 N-vl 的 T，两个源资源保持不变。N 分别为 32/64/128。浮点舍入和特殊值处理与已批准的 rv_fsub 一致，不能替换成旧包的 QCP fp32_sub。

请由统一库维护者补充接口、生成清单和相应验证/逐比特差分，并由监督者指定新发布版本。请求不涉及修改 A/Bopt、不增加公理、不改变运算观察关系。

依 E1-BATCH-NSV 第 3.4 节及 E1-COMMON 的“库里缺的 intrinsic，写进 REQUEST-INTRINSIC.md，然后停下等监督者补库”停止本轮。

## 2026-11-29 状态更新

监督者 MSG-LIB174 指定 v1.7.4；三个 VLEN 已包含所请求合同。此请求已解决，恢复第二阶段。旧审计文件保留为历史缺项证据，不作为新库覆盖结论。
