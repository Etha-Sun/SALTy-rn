针对 x32-transposec，只使用 Frama-C/WP 原生 tactics 组合，不加载自定义逻辑变换，不改变模型。

WP33 官方手册的 Domain Specific Tactics（27页）区分了 Array 与 Havoc：Array 拆分单点数组更新；Havoc 处理 assigns 导致的内存修改，按目标地址是否在修改范围内生成分支；Separated 可进一步展开对象基址/偏移关系。这正对应当前导出公式里的 memcpy(M,A,U,A,N)[P]，而不是 C 源中调用了 libc memcpy。所有 tactic 分支仍需实际关闭。

原生 Instance tactic 用 P1 等参数实例化已有全称事实；计划把向量 load/store 的 j 点分别实例化，再检查线性化偏移等式。这样可以区分索引代数、输入 frame 和向量局部对象 frame，而不是靠增加超时混在一条 row 目标内。

官方来源：https://www.frama-c.com/download/frama-c-wp-manual.pdf （§2.3.8、§2.3.10、§2.5）。本机实际 -wp-tactic Wp.havoc 和 Wp.instance 均已确认注册；更详细行为只读检查了安装目录 lib/frama-c-wp/core/TacHavoc.ml。复用的是标准 tactic，未修改工具源码。

2026-10-20 Typed pointer entry 的实际量词上下文诊断：`entry-heap-clear-v01` 使用只读 `symbol_view.ml` 在精确 `typed_raw_fma_test_rvv_loop_invariant_pilot_outer_output_pointer_established` 的 Qed term 上检查函数身份，得到 valid_rd/3、valid_rw/3、separated/4（memaddr），linked/1（memaddr）、framed/1（memory），is_sint32_chunk/1、is_uint32_chunk/1、is_uint64_chunk/1（generated）。9975模型锁全相同。不能从SMT打印名猜Qed pattern，尤其native frontend与Typed frontend要分别提取。

对这个纯指针等式，清除局部数据forall、valid/separated/framed/chunk假设并展开shift_uint32，然后调用显式SMT。`Wp.clear`删除假设只会加强目标，不引入新的语义事实，所有分支仍须闭合。标量is_sint32/is_uint64、等式与算术边界保留。真实script的19步为：1条forall、4条valid、1条separated、1条framed、9条sint32_chunk、1条uint64_chunk、2条shift_uint32展开。linked模式尝试但没有显式success，不能算作手动删除；它/uint32_chunk可能在其余heap/data事实清除后被依赖裁剪。

WP按invariant property名生成建立/保持两个VC，CLI property筛选不能区分。单entry实验用 `\goal(P==shift_uint32(Q,I)),\when(P==Q)` 的初始化等式guard限定进入策略，保持目标实测none/0tactics/无SMT；没有删掉其程序义务。entry01正式结果总6.270秒、CVC5 0.119秒、19tactics/Qed2.12秒、输入未变、错误为空。其SMT task与原始proof script都已固定在entry-evidence.json。此前v02只清局部forall+展开shift，最早entry仍SMT timeout；此次额外heap/type上下文削减成功，支持该处超时属于上下文干扰，不支持“某一个谓词就是唯一根因”或“所有剩余goal同因”的更强结论。

仅修改版RVV pilot的一条VC实际关闭，未证明原uintptr实现或完整variant。root随后授权相同方法迁到原9条pointer scope，独立rvv-address-pilot-v03保留4条green和5条pending、不新增cut/前提、不扩NEON/fullbody，结果单独记录。若保持目标仍失败则停止该有限路线。
