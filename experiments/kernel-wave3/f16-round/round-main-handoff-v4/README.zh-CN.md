# round main handoff v4，保留的有限诊断

基于 round-latest-case 的固定原始源码和完整 vget2 helper。普通 C / public spec 不变，5609 tokens；独立 direct native32 Bytes 模型，不继承历史 v6 整核计数。

实际 main 39/41，包含原4条 vget2 caller 前件、31条新 assert、3条新增循环不变量的6条建立/保持义务。唯一两条未证为 round_frame_separated_2/3，即实际 input[2]/[3] 与两lane output store footprint 的分离。原4前件虽绿，依赖这些未证新 cuts，故净关闭0。

完整 helper 9/9，globals14/14，controls4/6且两个未证正是false与任意same_value负控制。3445项运行输入 posthash 均一致。精确 raw / 命令 / 输入 / 时间和范围在 diagnostics/。后续另建v5，不改v4或历史运行。plain中原model lock仅作历史来源，实际锁为sqrt/model-native32-direct/float_model_lock.json。
