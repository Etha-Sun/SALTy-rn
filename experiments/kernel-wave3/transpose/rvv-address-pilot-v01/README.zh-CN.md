这是普通C修改版的小范围RVV地址试验，独立身份x32-transposec-rvv-address-pilot，admission_eligible=false；不是原kernel proof升级，也没有原版/变体等价定理。原普通C完整保存在original/。frozen历史继承字段记录前身，当前修改范围以ordinary_c_variant与ordinary-c.diff为准。

普通C只修改RVV两句：i的uintptr byte偏移改成element偏移，并加if(bh>1)避免末次无用i形成超出one-past的指针；output的uintptr byte偏移改成vl*(output_stride/sizeof(uint32_t))元素偏移。原动态VL、行/列while循环、load与strided store intrinsic全部保留。NEON普通C、公开spec/domain、原shim和模型不改；NEON的10处uintptr与shim实际body闭包债务仍存在，不把pilot称整核。

内部i不变式仅在bh>0要求地址关系，即完成最后一行时不要求一个再不会使用的i；推进assert仅在bh>1成立。公开post/frame/termination/RTE目标保留。先检查新命名pointer建立/保持与advance共9目标；随后需要完整test_rvv body与所有caller precondition/RTE，此外仍有全闭包债务。

严格v10 prepare通过，修改版2638tokens（原2643）；这是明确的普通C差异，不能称原token不变。proof.patch相对修改版plain仅含证明注释。全部7源fresh patch/canonical逐字审计通过。v10 checker仅把身份和精确review SHA改为本变体，sha/baseline/run AST相同；实际把本case伪标原kernel时被guard拒绝。

LLVM普通程序24函数中仅test_rvv IR变化，另外23函数逐字相同。264个有限宽/高/stride用例的原NEON/原RVV/新RVV与独立矩阵转置参考一致，检查输出全span/padding/canary和input不变；ASan+UBSan启用。smoke01的LeakSanitizer因ptrace环境报错保留；smoke02只关闭leak detector后成功。有限测试不证明全域等价或抽象指针合法性。

入口：python3 experiments/kernel-wave3/transpose/rvv-address-pilot-v01/diagnose.py controls controls01；合格后pointer-core pointers01（9个实际地址目标，WP64/30s1024MiB，总900s）。若有实际改善再用rvv-body body01完整函数body，不启动原NEON/整核准入。
