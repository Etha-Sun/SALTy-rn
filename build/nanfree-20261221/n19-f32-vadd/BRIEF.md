# 任务:c19-f32-vadd 去掉"无 NaN"条件

- 原包(只读):`/scratch/meridian/88/tools/lean/build/e1-codex-20261111/c19-f32-vadd/work/pkg`,先读同级的 `REPORT.md`
- 你的目录:当前 `work/`,成品放 `work/pkg`
- 目标、规格要求、路线、门禁和边界都在公共说明里,逐条照做
- 本题重点:加法。Inf + (-Inf) 产生 NaN 时两侧都应是默认 NaN;NEON 关系允许交换操作数,需要加法交换律或对两种顺序分别证 `nan_eqv`。
- 环境:先读 `/scratch/meridian/88/tools/lean/build/nanfree-20261221/n21-f32-vmul/work/ENV-NOTES.md`,直接沿用已验证的重新钉住方法(自己核对哈希);也可以参考该目录 `pkg/` 里已经编过的引理和注解写法。
