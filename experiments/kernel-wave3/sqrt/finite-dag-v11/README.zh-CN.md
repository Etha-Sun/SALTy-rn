# v11同时展开16层定义（冻结失败）

同C/logic为v10，仅增加两侧checked Wp.unfold。目标匹配、展开动作成功且生成1子目标，但子目标仍timeout/OOM：最终单目标raw0/1(73.337s)，完整scope208/209(79.918s)，不能把Strategy proved日志当最终VC成功。globals9/9，controls4/6 gate=true，source/runner/3418模型全不变。v12在同逻辑/普通C上尝试3次精确Wp.instance，先上下界再中间区间。未证原while/IEEE，未新增kernel准入。
