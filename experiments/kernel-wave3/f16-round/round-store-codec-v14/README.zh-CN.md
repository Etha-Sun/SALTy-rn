从round v11迁移完整sqrt store支持：两条共享codec lemma与它们的真实WP义务（非NaN encode/decode同值、uint32范围），以及4个store的已写前缀assigns与checked策略。

同一native32-direct固定3418模型，无ordinary C/public spec/函数合同变化；普通C5609token通过prepare。先16个global义务与控制，成功再48个完整store body；新lemma未证明前不宣称其caller闭包。v12/v13诊断和行政耗尽保留。

实际两轮fresh：stores01 48/48（18.375s）、root-stores02 48/48（18.531s），globals各16/16，controls各4/6且只有原false/arbitrary负控未证；源码/模型/runtime输入均未变，同一goal/property/function/file/line/smoke多集精确相等。review.json列5个原store失败目标、新2条lemma实际全局证明、持久proofscripts及hash。该共享store依赖范围闭合，仍非完整79函数kernel准入。
