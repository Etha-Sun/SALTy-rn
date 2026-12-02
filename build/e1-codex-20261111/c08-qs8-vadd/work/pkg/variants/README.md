# [VEKTO-V-候选] Bopt：输出零点移到窄化后

MSG-03c 已允许按本目录 patch 生成语义修复变体，再由批准工具 lowering；此前 REQUEST-TOOL 中的生成流程问题已解除。本变体未修改 A 或原 Bopt。

`Bopt_fixed-output-zero-point.patch` 对冻结 Bopt 以 `patch --fuzz=0` 应用，生成 `qs8-vadd-minmax.Bopt_fixed-rvv.c`。只有两处实质变化：取消输出零点提前折入32位累加器；在32→16饱和窄化后用 `vsadd_vx_i16m4` 饱和加输出零点。注释对应更新，其余代码保持。

这恢复 A 的饱和/加零点顺序，保留 VLA、LMUL、vmadd/vmacc 和最终夹取。该修复还消除负输出零点的有符号左移。原版反例保持为主结果，不用额外前提排除它。修复增加每个VLA块一条向量饱和加法，实际性能未测；整核证明状态由 REPORT/status 记录。
