# 监督者审批 BOPT-001（2026-11-29）
批准修复，但**采用改动更小的写法**：只把 Bopt 第 7–12 行重复定义的结构体里两个 `uint8_t` 字段改成 `uint32_t`，也就是 2 行，使布局与 XNNPACK `microparams.h:142-147` 一致（字段宽度和偏移都相同）。
不采用 `#include "src/xnnpack/microparams.h"`。理由有两点：最小修复政策要求改动尽量小；把 XNNPACK 的大头文件引入 QCP 单元，会带进大量宏和类型，增加解析风险。
harness 里结构体重复定义的冲突，在 difftest 一侧解决：像你已经做的那样按表示重放，或者在单独的翻译单元里编译。这不改 Bopt。
登记为 V-candidate（BOPT-001 的最小修复），用户最后统一审阅。统一库缺的 intrinsic 由 clib-rvv3 补成 v1.7.4，补完我会通知你继续。
