这是 x32-transposec 的独立 modular-v9 审查稿和有限诊断，尚未证明合同、整核或原行映射目标。

公开 spec、普通 C、shim 和原 Typed+raw 模型保持冻结。新内部合同仅投影 equivalent 的原合法域到 test_neon/test_rvv：原 w/h/is/os 范围、padding、input/output valid 和 separation，没有额外限制。11项 requires 的逐条源域映射在 review/contract-domain-map.json；每项都必须由真正的 equivalent 调用前提目标检查，不能只凭文字解释。kernel_rows 覆盖符号长宽；kernel_padding 保留所有公开观察的unused stride slots；kernel_input_frame 保留原可读输入。Pre 指针、步长和内存值显式捕获。

独立 modular_v9.py 由 tools/shim_c_campaign_modular_v8.py 派生。基线run/baseline/sha三个函数AST完全相同，review/checker-delta.json与完整diff记录修改：实验ROOT/import路径、精确transpose合同hash、删除一般only_ensures例外。只有x32-transposec和 review/kernel-contracts-v9.json 的精确SHA/逐字合同可注入。原工具没有改动。实际3项guard反例probe均被拒绝：修改核准pre、另加ensures false、冒用其它kernel身份；这是验收策略测试，不是kernel语义证明。

case/frozen.json SHA72c1c30415bb9635e2e3f528faf198a6cb6ab667f2f1ac1247fd973b5960eee9，proof.patch SHA8e19cd07125cb50a6f259e4d334fab58531fc5ae739ef785b28d80c1cda5ba8f。原checker式strict prepare已实际通过，普通/预处理2643tokens、公开spec字节不变，尚未运行完整WP。

完整入口 replay_v9.py 必须检查每个真实kernel body、wrapper调用前提和最终后置、所有reachable real/ghost helpers/global以及RTE/frame/termination。它不inline kernels，也没有添加选取property/function的捷径。完整负控制仍包含同一annotated unit；额外拒绝failed负例和显式IPC/Why3/export错误。不能只利用新postcondition而跳过真实body。

诊断入口 diagnose.py 始终 complete=false/admitted=false：

- controls：同完整unit的true/false门禁；180秒。
- rvv-core：真实test_rvv内部13个row/stride/frame目标，与旧inline-equivalent范围分开记录。
- connections：equivalent两次kernel调用的11项requires，核对公共域投影。
- rvv-body、caller：以后在有根据时分别检查完整RVV函数body或真实wrapper；仍不等于全部helper/global闭包。

以上诊断WP64、单SMT30秒/1024MiB，总900秒。新模块与旧row-v02的结果不能合计成整核。若最终需要改uintptr普通C，将另建明确修改版本并保留原版，原版到修改版关系须独立检查，当前没有任何这种变更或等价性结论。
