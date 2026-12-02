# W35：E2 s8-maxpool / u8-maxpool（9p）（x86 → RVV + HVX）

按顺序读：`build/e2e3-workers-20261106/E2-COMMON.zh-CN.md`、`E2-COMMON-ADDENDUM-20261113.zh-CN.md`、**`E2-STARTER-KIT-20261113.zh-CN.md`（约束和可用的帮助都在这里，优先级最高）**；你的 `work/` 里还有三份 `SUPERVISOR-NOTICE-*.md`（C-018、x86 出参形式、NaN 新规则），也要读。

- 操作与源：E2-13。x86 源 `src/s8-maxpool/gen/s8-maxpool-9p-minmax-sse41-u16.c`、`src/u8-maxpool/gen/u8-maxpool-9p-minmax-sse2-u16.c`（以 `maxpool-config.c` 为准）。
- 目标：RVV + HVX。
- 说明：整数。s8 与 u8 记为一个算子族、两个变体，逐个列出。注意指针表输入和 `XNN_OOB_READS`，可参考 E1 的 f32-maxpool（c05）。
- **可复用的旧包（优先看）：** build/e1-codex-20261111/c05-maxpool 和 c07-argmaxpool（指针表输入、行指针加偏移、C-031、窗口读取；已批准）；w03-hvx-probe 与 w04-e3-s8rmax（s8 最大值的 HVX/RVV 做法与 `_tu` 问题）；w17-e3-rminmax-family。
- 已完成的 E2 参考：`w06-e2-x8lut`（含 HVX）、`w07-e2-qs8vprelu`、`w10-e2-f32vsigmoid`、`w08-e2-f32ibilinear`、`w09-e2-f32velu`，包结构见 `w01-v2-template`。
- **本轮只做第一阶段：写 `work/PLAN.md` 就停**，不要生成目标代码或开始证明。PLAN 的内容见 ADDENDUM 末尾。
- 你可以用 WebFetch/WebSearch 查文档（只读），引用写 URL 和访问日期；不要把项目内容发到外部。
