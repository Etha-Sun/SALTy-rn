# W34：E2 xx-pad（x86 → RVV + HVX）

按顺序读：`build/e2e3-workers-20261106/E2-COMMON.zh-CN.md`、`E2-COMMON-ADDENDUM-20261113.zh-CN.md`、**`E2-STARTER-KIT-20261113.zh-CN.md`（约束和可用的帮助都在这里，优先级最高）**；你的 `work/` 里还有三份 `SUPERVISOR-NOTICE-*.md`（C-018、x86 出参形式、NaN 新规则），也要读。

- 操作与源：E2-23。x86 源 `src/xx-pad/xx-pad-p16-sse2-u16.c`（以 `src/configs/xx-pad-config.c` 为准）。
- 目标：RVV + HVX。
- 说明：整数、字节填充。观察关系逐字节相等。
- **可复用的旧包（优先看）：** w06-e2-x8lut（HVX 整数字节 kernel 的完整做法）；build/e1-codex-20261111/c17-x32-packw（填充槽、只写部分位置的 store 窗口）；w01-v2-template。
- 已完成的 E2 参考：`w06-e2-x8lut`（含 HVX）、`w07-e2-qs8vprelu`、`w10-e2-f32vsigmoid`、`w08-e2-f32ibilinear`、`w09-e2-f32velu`，包结构见 `w01-v2-template`。
- **本轮只做第一阶段：写 `work/PLAN.md` 就停**，不要生成目标代码或开始证明。PLAN 的内容见 ADDENDUM 末尾。
- 你可以用 WebFetch/WebSearch 查文档（只读），引用写 URL 和访问日期；不要把项目内容发到外部。
