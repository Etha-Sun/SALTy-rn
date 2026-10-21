v05是同普通C/spec/contracts/model的proof-only迁移候选，仍为明确标识的normalized RVV/typed-stride C/shim修改版，不是原kernel准入。

继承load-valid-v01已checked方法：input allocation建立/保持+load两callpre原4/4（32.783秒）；新增valid_rd/valid_rw目标guard，其他callee值不变量不进入该清理。store stride的actual Qed残余仅min(bw,32)*stride<=PTRDIFF_MAX，采用精确乘积guard后清无关heap，未添加前件/cut/helper/axiom。最初modulo guard未匹配的无SMT setup保留，不作proof失败/成功。

strict2632tokens，7源fresh --fuzz0/canonical逐字通过，仅harness proof注释不同；none145/46与v04完整goal IDs相同。最终7目标无SMT预览：14/37/40/45/42步、两vl项Qed；五body no-SMT全36生成。单独callee名字过滤的旧preview得到0/0，属于无效选择且不计结果。

正式controls01合格3/4、32.704秒；同snapshot完整5callee callee01全36/36、14.364秒，root02独立fresh再36/36、14.393秒。两轮精确集合、全部before/current输入锁和真实必要叶均独审持久在evidence/body-callee01-root02。

完整main入口check_main.py main01门控两轮36与control后，global tip+最后CLI RteLeaf fallback，无property过滤，全99实际raw（含terminates/exits）。原300秒/WP32/SMT30秒1024MiB/depth64。旧v04把97写死的预测错误已只在新runner修正，旧runner/raw稳定。当前等host main结果，不拼接旧83或局部4项计数；51前驱、11callpre、全部数据/分离/frame/assigns债务仍保留。
