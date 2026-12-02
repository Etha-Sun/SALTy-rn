# W38：E2 f32-vmulcaddc-minmax（x86 → 仅 RVV）

按顺序读：`build/e2e3-workers-20261106/E2-COMMON.zh-CN.md`、`E2-COMMON-ADDENDUM-20261113.zh-CN.md`、**`E2-STARTER-KIT-20261113.zh-CN.md`（约束和可用的帮助都在这里，优先级最高）**；你的 `work/` 里还有三份 `SUPERVISOR-NOTICE-*.md`（C-018、x86 出参形式、NaN 新规则），也要读。

- 操作与源：E2-09。x86 源 `src/f32-vmulcaddc/gen/f32-vmulcaddc-c4-minmax-sse-2x.c`（以 `vmulcaddc-config.c` 为准）。
- 目标：仅 RVV。
- 说明：浮点，HVX 目标做不了（QEMU 不执行浮点 HVX），PLAN 里确认并说明。逐位复现源的运算顺序与 FMA 选择，NaN 沿用 C-017。
- **可复用的旧包（优先看）：** w10-e2-f32vsigmoid、w09-e2-f32velu、w08-e2-f32ibilinear（AVX/SSE→RVV 的浮点逐位复现、FMA 选择）；E1 的 c15、c16（RVV 向量乘加的写法）。
- 已完成的 E2 参考：`w06-e2-x8lut`（含 HVX）、`w07-e2-qs8vprelu`、`w10-e2-f32vsigmoid`、`w08-e2-f32ibilinear`、`w09-e2-f32velu`，包结构见 `w01-v2-template`。
- **本轮只做第一阶段：写 `work/PLAN.md` 就停**，不要生成目标代码或开始证明。PLAN 的内容见 ADDENDUM 末尾。
- 你可以用 WebFetch/WebSearch 查文档（只读），引用写 URL 和访问日期；不要把项目内容发到外部。
