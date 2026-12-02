# w32-intr-rvv-hvx：统一 intrinsic 合同库（本 worker 负责：RVV（含 vsetvl 模型，需支持 VLEN 128/256/512 参数化）和 HVX（含 qcp_p_copy_HVX_Vector））

先读 `../INTRINSICS-COMMON.zh-CN.md`（共同要求），再读 `../COMMON-RULES.zh-CN.md` 中有关 intrinsic 合同、门禁最低要求和禁用公理的各节。

本 worker 只负责上面括号里的 ISA。其他 ISA 由另外两个 worker 负责：w30 x86、w31 NEON、w32 RVV+HVX。各自的规范库放在各自的 `work/lib/<isa>/` 里，最后由监督者合到一个共享位置。

第一阶段交付：
- `inventory.json`；
- 不一致清单的初稿，写在 REPORT.md 第 1 节，按严重程度排序；
- 规范库的设计说明 `DESIGN.md`，写清统一表示、内存形状、NaN 和关系式的约定。

写完这些就停下，等监督者审。第二阶段再写规范库、交叉核对引理和差分测试。
