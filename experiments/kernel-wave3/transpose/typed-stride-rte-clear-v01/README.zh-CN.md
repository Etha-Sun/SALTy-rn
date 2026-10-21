仅typed-stride-pilot-v01新shim的一个RTE mem_access目标，原body仍32/36。独立copy只加proof策略，无新cut/前件/函数；全部7C/H普通tokens与新pilot相同，公开合同/模型不变。保留linked和valid_rw原span、scalar bounds；清除无关数据forall/chunk/framed并展开shift_uint32。

无SMT preview01实际只生成1目标，8tactics执行、0其他VC、2.677秒、errors空/unchanged；unknown不是solver proof失败。host：python3 experiments/kernel-wave3/transpose/typed-stride-rte-clear-v01/run.py check rte01，180秒总/WP32/SMT30秒1024MiB，tip-only显式SMT叶。不能计完整5body/main/NEON/原kernel。

root正式rte01实际1/1 valid、3.747秒，CVC5 0.43秒、8tactics、0其他VC，errors空/unchanged。真实8条clear/unfold单分支树及唯一valid叶已逐项核对并持久化evidence/actual-rte-script.json；这不是完整body关闭。
