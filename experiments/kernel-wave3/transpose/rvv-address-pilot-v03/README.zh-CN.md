独立普通C修改版RVV pilot，保持v02全部普通C/公开spec/域/shim/模型合同，只有harness的proof策略变化。

将entry-heap-clear-v01的真实sound clear/unfold迁到原有9条pointer目标，保留4条green+5条pending；不加cut/axiom/前置条件，不扩NEON或完整body。删除无关局部forall、valid_rd/rw、separated、linked/framed及chunk假设是加强结论；保留初始化/loop等式、标量边界与算术。随后展开shift_uint32并使用显式CVC5/Z3各30秒/1024MiB，tip-only/depth64/WP64，总900秒。

proof SHA15b7644ea324f30be78de7ee9cb23beb7ea9f7fdb1dbb8cf80b7659c2a446b85；frozen SHA33ab16f7be782583ce28eccf5640047758bb23246a1267e57a0fba9894bc48c5。原独立checker strictprepare2638tokens、GNU patch --fuzz=0全7文件与canonical实际逐字审计通过，仅harness与v02不同。none-prover syntax01只做parse/生成，不是proof。

先host controls：python3 experiments/kernel-wave3/transpose/rvv-address-pilot-v03/diagnose.py controls controls01；accepted后host：python3 experiments/kernel-wave3/transpose/rvv-address-pilot-v03/diagnose.py pointer-core pointers01。若保持目标仍因缺关系失败则停止此路线；不作整kernel声称。

正式结果：controls01合格3/4、32.605秒；pointers01实际9/9、128.444秒；root独立fresh root02实际9/9、138.470秒。两轮errors空/inputs unchanged。pointer-review.json逐项核对相同9goal及两轮18棵策略树、全部9981锁（包含原9975）、源和runners，全部有效叶无遗漏。仅9pointer scope闭合，其他完整body与caller债务仍在。下一同源依赖inventory位于rvv-v03-closure-inventory，不产生新candidate。
