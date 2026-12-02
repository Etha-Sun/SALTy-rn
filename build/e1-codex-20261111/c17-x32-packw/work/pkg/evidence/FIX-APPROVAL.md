# 监督者批准（2026-11-12）
批准 `FIX-PROPOSAL.md` 的推荐方案：奇数尾通道用 stride=8 字节的 `__riscv_vsse32_v_u32m2`（经 `static inline packw_store_single`），NULL bias header 的 `vse32` 长度 1→`vl2`。2 个逻辑改动点，+7/−9。理由：保留全部向量循环与 NC4/NC2 调度，只修与 XNNPACK packer（x2-ld2lane 91–104 行）不一致的写入；不读写填充槽。不采用"跨步 load 再段 store"的备选。
条件：批准后检查 RVV 汇编确认 helper 内联、仍为向量 store；性能未测，作为已知限制记录。库缺 `vsse32_v_u32m2` 合同，已派库维护者补（v1.6.3），完成前先做不依赖它的部分。

## 修订（2026-11-12）
工具 v1.19 不支持带向量形参的用户 helper（VECPARAM/VECCALL）。为避免新增工具规则，批准方案改为**不用 helper**：两处尾部直接写 `__riscv_vsse32_v_u32m2(p0w, 2 * sizeof(uint32_t), vw0, vl);`（各替换原 4 行 tuple 构造 + 段 store），NULL bias 头 `1`→`vl2` 不变。逻辑改动点仍为 2，行数约 +3/−9。其余条件不变。
