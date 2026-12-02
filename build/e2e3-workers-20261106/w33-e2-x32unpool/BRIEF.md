# W33：E2 x32-unpool（x86 → RVV + HVX）

按顺序读：`build/e2e3-workers-20261106/E2-COMMON.zh-CN.md`、`E2-COMMON-ADDENDUM-20261113.zh-CN.md`、**`E2-STARTER-KIT-20261113.zh-CN.md`（约束和可用的帮助都在这里，优先级最高）**；你的 `work/` 里还有三份 `SUPERVISOR-NOTICE-*.md`（C-018、x86 出参形式、NaN 新规则），也要读。

- 操作与源：E2-22。x86 源 `src/x32-unpool/x32-unpool-sse2.c`（以 `src/configs/unpool-config.c` 实际注册为准）。
- 目标：RVV + HVX。
- 说明：整数、数据搬运，先用它探路：验证 HVX 工具链并给统一库补第一批 HVX intrinsic，作为后面各批的复用基础。
- **可复用的旧包（优先看）：** w26-e3-transposec（x32-transposec，数据搬运，含 do-while 的 R38 和用户签字的 `bh = bh;`）；w06-e2-x8lut（HVX 整数目标和 QEMU v67 差分的做法）；w03-hvx-probe/work/notes/part2-research.md（HVX 指令用法）。
- 已完成的 E2 参考：`w06-e2-x8lut`（含 HVX）、`w07-e2-qs8vprelu`、`w10-e2-f32vsigmoid`、`w08-e2-f32ibilinear`、`w09-e2-f32velu`，包结构见 `w01-v2-template`。
- **本轮只做第一阶段：写 `work/PLAN.md` 就停**，不要生成目标代码或开始证明。PLAN 的内容见 ADDENDUM 末尾。
- 你可以用 WebFetch/WebSearch 查文档（只读），引用写 URL 和访问日期；不要把项目内容发到外部。
