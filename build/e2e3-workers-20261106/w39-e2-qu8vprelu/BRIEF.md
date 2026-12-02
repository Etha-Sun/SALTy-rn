# W39：E2 qu8-vprelu（含 vpreluc / vrpreluc）（x86 → 仅 RVV）

按顺序读：`build/e2e3-workers-20261106/E2-COMMON.zh-CN.md`、`E2-COMMON-ADDENDUM-20261113.zh-CN.md`、**`E2-STARTER-KIT-20261113.zh-CN.md`（约束和可用的帮助都在这里，优先级最高）**；你的 `work/` 里还有三份 `SUPERVISOR-NOTICE-*.md`（C-018、x86 出参形式、NaN 新规则），也要读。

- 操作与源：E2-02。x86 源 `src/qu8-vprelu/gen/qu8-vprelu-avx2-u16.c`，与已完成的 qs8-vprelu（`w07-e2-qs8vprelu`）同模板。
- 目标：仅 RVV。
- 说明：与 qs8-vprelu 同模板，最大程度复用 w07 的包、spec 与证明；它含 fp32 乘法，HVX 同样做不了。PLAN 里写明复用清单和与 w07 的差异。
- **可复用的旧包（优先看）：** w07-e2-qs8vprelu（同模板，尽量整包复用 spec、bridge、证明）；它含 fp32 乘法、clamp、magic-bias 取整，HVX 做不了（见 REPORT 第 97 行）。
- 已完成的 E2 参考：`w06-e2-x8lut`（含 HVX）、`w07-e2-qs8vprelu`、`w10-e2-f32vsigmoid`、`w08-e2-f32ibilinear`、`w09-e2-f32velu`，包结构见 `w01-v2-template`。
- **本轮只做第一阶段：写 `work/PLAN.md` 就停**，不要生成目标代码或开始证明。PLAN 的内容见 ADDENDUM 末尾。
- 你可以用 WebFetch/WebSearch 查文档（只读），引用写 URL 和访问日期；不要把项目内容发到外部。
