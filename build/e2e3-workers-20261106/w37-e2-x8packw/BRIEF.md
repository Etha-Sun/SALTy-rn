# W37：E2 x8-packw-gemm-goi（x86 → RVV + HVX）

按顺序读：`build/e2e3-workers-20261106/E2-COMMON.zh-CN.md`、`E2-COMMON-ADDENDUM-20261113.zh-CN.md`、**`E2-STARTER-KIT-20261113.zh-CN.md`（约束和可用的帮助都在这里，优先级最高）**；你的 `work/` 里还有三份 `SUPERVISOR-NOTICE-*.md`（C-018、x86 出参形式、NaN 新规则），也要读。

- 操作与源：E2-18。x86 源 `src/x8-packw/gen/x8-packw-x8c8-gemm-goi-avx2.c`。注意：该 kernel 未被 config 注册（config 用 scalar_u2），PLAN 里写明这一点及其对计数的影响。
- 目标：RVV + HVX。
- 说明：整数、数据重排与布局。可参考 E1 的 c17 x32-packw 的布局与填充槽结论。
- **可复用的旧包（优先看）：** build/e1-codex-20261111/c17-x32-packw（x32 packw 的布局、填充槽、vsse32 稀疏写，已批准的最小修复）；c11（跨步载入）；w06-e2-x8lut（HVX）。
- 已完成的 E2 参考：`w06-e2-x8lut`（含 HVX）、`w07-e2-qs8vprelu`、`w10-e2-f32vsigmoid`、`w08-e2-f32ibilinear`、`w09-e2-f32velu`，包结构见 `w01-v2-template`。
- **本轮只做第一阶段：写 `work/PLAN.md` 就停**，不要生成目标代码或开始证明。PLAN 的内容见 ADDENDUM 末尾。
- 你可以用 WebFetch/WebSearch 查文档（只读），引用写 URL 和访问日期；不要把项目内容发到外部。
