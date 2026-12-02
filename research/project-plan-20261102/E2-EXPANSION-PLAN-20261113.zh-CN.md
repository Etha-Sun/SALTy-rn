# E2 扩展规划：以 HVX 为重点、堆数量（2026-11-13，草案，待用户确认）

前提：沿用 11-12 确立的全部审计规则（见 `E1-COMMON`、`GROUP-MEETING-METHOD`）。本文的数字都是估计，不是实测。

## 1. 数量怎么算才诚实

用户要堆数量，所以先规定计数口径，避免被追问：
- **算子数、迁移数、证明数分开报。** 用户 11-13 裁定：一个算子迁移到 RVV 和 HVX 两个目标，算**两次迁移**。主数字报迁移数，同时报算子数。
- **同一模板的变体不算独立算子**：vprelu / vpreluc / vrpreluc、各个 transposec 宽度，各记一个"算子族"，族内逐个列出。
- **选样规则先冻结再做**，不按"容易证"挑；难的和失败的也要报。
- 每个算子写明满足哪一档缺失条件（RVV/HVX 在固定提交里没有原生 kernel）。

## 2. 审计规则怎么落到 E2

E2 的目标代码是我们生成的新代码，"最小修复"不直接适用，对应的规则是：
1. **目标代码保持源码的算法**：同样的多项式、同样的结构，不为了好证而简化算法、不改成标量实现、不去向量化。
2. **x86 源码不改。** 任何对源码的改动先交 `FIX-PROPOSAL.md` 经监督者批准。
3. **记录目标生成**：生成次数、每次改了什么，定稿后冻结哈希（E2 的 ledger 已有此字段）。
4. **所有偏离照旧登记**（C/R/V/G/M，附依据和原始反例），并按五类来源归类；NaN 沿用 C-017 / C-017b，不修。
5. **intrinsic 一律走统一库**：缺的提需求，由库维护者补并复检；worker 不写 spec。HVX 库目前只有约 10 个 intrinsic，是主要瓶颈。
6. 门禁、包自包含可搬移、复检、无战术级 timeout、C 代码和补丁无中文，全部照旧。

## 3. HVX 的风险（要先说清）

- 统一库的 HVX 部分很小，每扩一个算子几乎都要先补 intrinsic。
- 用的是 Hexagon 的 QEMU，之前 qs8-vprelu 的 HVX 因为 QEMU 缺 qf32 做不了。涉及 f32 的算子可能同样受限，需要先用一个小例子探路。
- 这轮搜索确认：候选里只有 qs8-packw 在 XNNPACK 里已有 HVX，其余没有。

## 4. 批次

| 批 | 算子（族） | 目标 | 估计个数 | 估计单个成本 | 说明 |
|---|---|---|---|---|---|
| 0 探路 | x32-unpool（或 xx-pad） | RVV + HVX | 1 | $20–40 | 先验证 HVX 工具链、补第一批 HVX intrinsic，作为后面各批的复用基础 |
| 1 整数、数据搬运 | x32-unpool、xx-pad、x8/x16/x24/x64-transposec、s8/u8-maxpool、s8/u8-ibilinear、x8-packw、qu8-vprelu | RVV；其中 HVX 能做的都做 | 约 7 个族 | RVV $15–30，HVX 再加 $15–40 | 整数精确，难点主要在 HVX 指令选择 |
| 2 浮点、中等 | f32-vmulcaddc、f32-vscaleexpminusmax、f32-ibilinear-chw、f32-raddexpminusmax、f32-vscaleextexp、qs8-packw | RVV；HVX 视 QEMU 能力 | 约 6 个 | $30–60 | expminusmax 一族是 softmax 的组成部分，和 E4 有关 |
| 3 补 HVX 到已做的 5 个 | f32-vsigmoid、f32-velu、f32-ibilinear、qs8-vprelu | HVX | 约 3–4 条 | $40–80 | vprelu 受 qf32 限制，可能做不了；vsigmoid、velu 难度高 |
| 不做 | gemm 类、f16 一族 | — | — | — | f16 要先补库，gemm 过难；本轮不做 |

**数量预期（估计）：** 算子族从 5 个扩到约 18–19 个；源→目标关系（RVV + HVX）从 6 条扩到约 25–30 条。

**成本（估计）：** 批 0 加 批 1 约 $200–400，批 2 约 $200–350，批 3 约 $100–200。全部约 $500–950。

## 5. 每批的流程

1. worker 先写 `PLAN.md`（源码结构、目标思路、缺哪些 intrinsic）就停，监督者审完才继续；
2. 缺的 intrinsic 汇总给库维护者，复检发布后再进入证明；
3. 目标代码生成、差分测试、证明、门禁；
4. 监督者复检、写批准记录、登记条件。

## 6. 待用户决定

1. 先做哪几批、先探路再铺开，还是直接铺开；
2. 预算：全部约 $500–950，现有 API 余额约 $158，需要提高预算或分摊到新的 Claude 账户；
3. 用什么引擎：建议 E2 用新账户的 Claude（E2 之前就是 Claude Sonnet 做的），E1 剩下的继续用 Codex API；
4. 是否先查一遍上游 master，确认这些算子在 2026-03-24 之后没有新增 RVV/HVX 实现。

## 7. 11-13 用户裁定与已启动的工作

- **计数：** 一个算子做两个目标算两次迁移（见第 1 节）。
- **引擎：** 所有 E1 相关用 GPT（Codex），所有 E2 用 Sonnet。
- **HVX：** 找 HVX 兼容的算子。判据：QEMU（7.2、11.1.3）不能执行 HVX 的 qf32 / IEEE 浮点指令，所以**只用整数、字节、数据搬运的算子**才做 HVX；浮点算子只做 RVV。HVX 兼容候选：x32-unpool、xx-pad、x8/x16/x24/x64-transposec、s8/u8-maxpool、x8-packw；待探路：s8/u8-ibilinear（含整数乘加）。不兼容（浮点）：vsigmoid、velu、ibilinear、vmulcaddc、expminusmax 一族、qs8/qu8-vprelu。
- **已启动（第一阶段，只写 PLAN.md）的 7 个 Sonnet worker：** w33 x32-unpool（探路，RVV + HVX）、w34 xx-pad（RVV + HVX）、w35 s8/u8-maxpool（RVV + HVX）、w36 transposec 族（RVV + HVX）、w37 x8-packw（RVV + HVX）、w38 f32-vmulcaddc（仅 RVV）、w39 qu8-vprelu（仅 RVV，复用 w07）。按此计，若全部成功，新增迁移约 12–16 次。
- **E1 重启 6 题（Codex API，Flex 新线程）：** c03、c04、c09、c10、c11、c17。
- 规则补充见 `build/e2e3-workers-20261106/E2-COMMON-ADDENDUM-20261113.zh-CN.md`。
