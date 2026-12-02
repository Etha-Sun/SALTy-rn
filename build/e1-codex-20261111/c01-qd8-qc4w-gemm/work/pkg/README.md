# c01：原版 A/Bopt 的 C-017b 条件等价验证包

目标：[VEKTO-C-017b]所有浮点输入、参数和中间结果非NaN时，冻结原版NEON A与原版RVV Bopt具有相同数值观察。VLEN128/256/512；C-018及已批准的内存/布局前提见spec/DOMAIN.md。不修改kernel，不包含NaN修复补丁或修复源。已撤销的旧证明包仅保留于work/history。

统一intrinsic库固定v1.6.2，源码规则工具v1.19。proof/coq/NoNanTrace.v给出可计算的布尔前提及其clamp引理；前任的fixed_clamp名称只代表数学参考模型，不是待证实现。

完整门禁命令：

```sh
python3 proof/check.py --jobs 32 --run-dir <空目录>
```

交付结论以完整门禁的status.json为准；任何部分运行均不能作为完整通过。原版NaN反例、所有输入有限仍生成NaN的反例继续保留。历史expected.json不重录。

C-017b检查器是Coq合同中的纯函数，不向kernel插入运行时检查或额外指令。所有2120个正文义务由固定直接脚本交Coq重查；emit-only仅生成待查脚本，固定返回rc3。
