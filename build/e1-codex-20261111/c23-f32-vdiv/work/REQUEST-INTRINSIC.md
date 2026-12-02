# c23：请求补充 RVV f32m4 除法合同

2026-11-29。指定只读库：`build/e2e3-workers-20261106/intrinsics-v1.7.3/`。

## 缺失项与使用点

原 intrinsic：`__riscv_vfdiv_vv_f32m4`。
所需指针化入口：`qcp_p_vfdiv_vv_f32m4`。

`impl/f32-vdiv.Bopt-rvv.c` 的流水循环、流水收尾、动态 VL 尾部各调用一次，共 3 处。必须支持 VLEN128/256/512，SEW32、LMUL4，对应容量 16/32/64。

检查 `rvv/rvv_contracts_vlen{128,256,512}.h`，均没有这个入口。已有 `qcp_p_vfdiv_vv_f32m2`，例如 vlen128 头文件第 600 行；它不是 m4 替代合同。其余源码直接调用均已覆盖，逐项结果与文件哈希见 intrinsic-audit.json。

## 建议语义（仅提案，不是本包合同）

沿用现有 m2 入口、共享 `rv_vfdiv_vv_list` 的算术语义和全库的别名/资源约定。容量 C = VLEN / 8，活动长度 0 <= vl <= C。读两份输入数组并保持资源，对输出活动前缀逐 lane 做 binary32 除法，非活动尾部沿用共享库的存在量化 tail 语义，不强制为零。不增加输入有限、除数非零、无 NaN 等新条件。

由库维护者提供三个 VLEN 的正式合同及必要的调用闭合/witness/差分证据、清单与 manifest/hash；若现有 rv_vfdiv_vv_list 或配套库门禁存在容量限制，也需一并审核。此处不要求创建新公理。

## 停止依据

E1-COMMON 复用来源第 1 条：库缺 intrinsic 时写 REQUEST-INTRINSIC.md 并停下；E1-BATCH-NSV 第 3.4 节保留此停止条件。本 work 未改库、未自定义合同、未改 A/Bopt，未绕用旧包 intrinsic 合同。补库后按 PLAN.md 恢复。

## 2026-11-29 恢复

MSG-LIB174.md 已指定使用 v1.7.4；新增三 VLEN 的 m4 除法合同已确认存在。本请求的原阻塞已解除，原文保留为历史记录，不代表仍需补库。
