# 任务:c28-f32-vcmul 去掉"无 NaN"条件

- 原包(只读):`/scratch/meridian/88/tools/lean/build/e1-codex-20261111/c28-f32-vcmul/work/pkg`,先读同级的 `REPORT.md`
- 你的目录:当前 `work/`,成品放 `work/pkg`
- 目标、规格要求、路线、门禁和边界都在公共说明里,逐条照做
- 本题重点:复数乘,每个输出有多步运算;中间结果可能是 NaN,需要 `nan_eqv` 对每一步运算的同余引理。先从两侧源码确认每一步的运算和操作数顺序完全对应,特别要确认不会出现"一边 NaN、一边是数值"。
- 环境:先读 `/scratch/meridian/88/tools/lean/build/nanfree-20261221/n21-f32-vmul/work/ENV-NOTES.md`,直接沿用已验证的重新钉住方法(自己核对哈希);也可以参考该目录 `pkg/` 里已经编过的引理和注解写法。
