# 任务:c27-f32-vlrelu 去掉"无 NaN"条件

- 原包(只读):`/scratch/meridian/88/tools/lean/build/e1-codex-20261111/c27-f32-vlrelu/work/pkg`,先读同级的 `REPORT.md`
- 你的目录:当前 `work/`,成品放 `work/pkg`
- 目标、规格要求、路线、门禁和边界都在公共说明里,逐条照做
- 本题重点:按符号位选择 x*slope 或 x;slope 可以是任意值,包括 NaN 和 Inf。未选中的分支原样输出 x(含 NaN 比特)。注意 Bopt 尾部会重叠写回一段已写过的输出,两次写的值必须一致。
- 环境:先读 `/scratch/meridian/88/tools/lean/build/nanfree-20261221/n21-f32-vmul/work/ENV-NOTES.md`,直接沿用已验证的重新钉住方法(自己核对哈希);也可以参考该目录 `pkg/` 里已经编过的引理和注解写法。
