# 动态VL与跨侧frame的局部闭包

此候选普通C与公开spec不变，仍保留完整IEEE sqrt后件；可从冻结输入零fuzz
重建，4316个Clang tokens相同。proof SHA为
`b5cb727f542b151087a8ddd41b68cdc1333fca82b01418de2454259b86cea90b`。

一个已checked的计数cut固定 `(size_t)(4*n)/4==n`，直接关闭原harness:17的left
读取保持性。另一个有实际body的动态VL helper逐lane调用已checked point helper，
将载入关系与sqrt结果关系合并；新增4个实际调用前提均已checked，并关闭原
rvv:31的值transport断言。未添加公共前提、logic axiom或无body函数合同。

同一快照：helper+point完整20/20、caller7/7、globals8/8、controls预期4/6。
所有组实际模型3418文件及输入前后同hash，详见review.json。scope可能重叠，
不相加作整核比例，也不将旧v26 full减2称为此候选已完成整核。

重建 `python3 experiments/kernel-wave3/sqrt/prepare_vl_candidate.py --name NEW`；
复验 `run_vl_candidate.py --build NEW --name UNIQUE --scope vl-helper` 与
`--scope vl-caller`；globals、controls分别选择对应scope。每goal30s/1024MiB。
受限环境可用外层bwrap，并加 `--already-in-bwrap`。原v23/24/25/26未修改。
