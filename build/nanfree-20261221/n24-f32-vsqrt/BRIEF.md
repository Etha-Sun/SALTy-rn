# 任务:c24-f32-vsqrt 去掉"无 NaN"条件

- 原包(只读):`/scratch/meridian/88/tools/lean/build/e1-codex-20261111/c24-f32-vsqrt/work/pkg`,先读同级的 `REPORT.md`
- 你的目录:当前 `work/`,成品放 `work/pkg`
- 目标、规格要求、路线、门禁和边界都在公共说明里,逐条照做
- 本题重点:开方,一元;负非零输入产生 NaN,-0 得 -0。原条件 `sqrt_ok` 同时排除了 NaN 和负数,两者都要去掉。
- 环境:先读 `/scratch/meridian/88/tools/lean/build/nanfree-20261221/n21-f32-vmul/work/ENV-NOTES.md`,直接沿用已验证的重新钉住方法(自己核对哈希);也可以参考该目录 `pkg/` 里已经编过的引理和注解写法。
