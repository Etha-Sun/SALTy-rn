本版只改proof_transpose_subrange私有ghost接口：从C层计算sn/dn/k/n的实参，改成传src/dst与原始H/IS/W/OS/bw/bh/vl。区间乘减在ACSL合同内以逻辑integer组合，消除实参nested unsigned to_uint64桥。实际函数body仍为空且必须证明其后置，所有caller precondition仍纳入19项core。没有公开前置条件、普通C、shim或模型修改。

严格v9 prepare通过2643tokens。audit_prepared.py独立fresh patch --fuzz=0重放，全部7个C/H逐字等于intended，再独立canonical恢复并逐字等于实际checker输入；与v03唯一源变化是rvv.c证明注释，u32_shim.c原全部注释完整继承。

none-prover实际caller公式：ps_original=true、ps_bounds=true、pa_stride=true；pa_bounds只剩H<=OS。此导出只是实际公式检查，fresh正反controls、helper完整body和core仍须实跑，不继承其他快照的计数。

入口：python3 experiments/kernel-wave3/transpose/modular-v04/diagnose.py controls controls01，合格后helpers helpers01与rvv-core core01。WP64、SMT30秒/1024MiB、900秒预算，所有selected诊断complete/admitted固定false。
