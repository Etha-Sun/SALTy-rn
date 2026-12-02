# W36：E2 x8 / x16 / x24 / x64-transposec（x86 → RVV + HVX）

按顺序读：`build/e2e3-workers-20261106/E2-COMMON.zh-CN.md`、`E2-COMMON-ADDENDUM-20261113.zh-CN.md`、**`E2-STARTER-KIT-20261113.zh-CN.md`（约束和可用的帮助都在这里，优先级最高）**；你的 `work/` 里还有三份 `SUPERVISOR-NOTICE-*.md`（C-018、x86 出参形式、NaN 新规则），也要读。

- 操作与源：E2-15。x86 源如 `src/x24-transposec/x24-transposec-4x4-ssse3.c`、`src/x16-transposec/gen/x16-transposec-8x8-reuse-multi-sse2.c`（以 `transpose-config.c` 为准）。
- 目标：RVV + HVX。
- 说明：整数、数据重排。一个算子族、4 个宽度：PLAN 里先决定做哪几个宽度、为什么，并说明与 E3-35 x32-transposec（`w26-e3-transposec`）的关系与可复用部分。
- **可复用的旧包（优先看）：** w26-e3-transposec（E3-35，x32 的 NEON↔SSE 完整包）；build/e1-codex-20261111/c11-x32-transposec（RVV 的跨步载入与 `_ustride` 库规格，QCP-017/018 的教训）。
- 已完成的 E2 参考：`w06-e2-x8lut`（含 HVX）、`w07-e2-qs8vprelu`、`w10-e2-f32vsigmoid`、`w08-e2-f32ibilinear`、`w09-e2-f32velu`，包结构见 `w01-v2-template`。
- **本轮只做第一阶段：写 `work/PLAN.md` 就停**，不要生成目标代码或开始证明。PLAN 的内容见 ADDENDUM 末尾。
- 你可以用 WebFetch/WebSearch 查文档（只读），引用写 URL 和访问日期；不要把项目内容发到外部。
