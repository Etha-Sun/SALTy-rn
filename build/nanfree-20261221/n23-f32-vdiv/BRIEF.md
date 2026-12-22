# 任务:c23-f32-vdiv 去掉"无 NaN"条件

- 原包(只读):`/scratch/meridian/88/tools/lean/build/e1-codex-20261111/c23-f32-vdiv/work/pkg`,先读同级的 `REPORT.md`
- 你的目录:当前 `work/`,成品放 `work/pkg`
- 目标、规格要求、路线、门禁和边界都在公共说明里,逐条照做
- 本题重点:除法,不可交换;0/0、Inf/Inf 产生 NaN,x/0 产生 Inf。Bopt 是流水循环,注意不变式里同时在途的两块数据。
- 环境:先读 `/scratch/meridian/88/tools/lean/build/nanfree-20261221/n21-f32-vmul/work/ENV-NOTES.md`,直接沿用已验证的重新钉住方法(自己核对哈希);也可以参考该目录 `pkg/` 里已经编过的引理和注解写法。
