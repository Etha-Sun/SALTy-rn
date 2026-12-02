# c14 / f32-vrndne：复用评估与执行计划

> MSG-06b 最终状态：已修复包外原件与辅助输入依赖，仅复制 pkg 到独立路径完整重放 rc=0（1370.898 秒）。验收为 relocations/msg06b-02/run/status.json；数学结论不变，详见 REPORT.md。


> 最终状态：MSG-04e 要求的全部阶段已完成。`runs/fresh-04e-complete04/status.json` 为 rc=0，312 项函数体 VC、全域桥接、全部 VLEN 调用方和正式差分/变异门禁均通过。最终条件及证据见 REPORT.md；以下计划和阶段描述保留为历史过程。


> 最新执行指示 MSG-04e-continue：已完整读取该消息及更新后的 E1-COMMON；工作量估计不再是停止理由。下面历史“估工后交接”条款作废。继续按 RVV→NEON→全域桥接→spec/门禁顺序推进，不缩域、不加公理。

> 2026-11-12 更新：已完整读取 MSG-03b-v16 与最新版 E1-COMMON。改用 v1.6，原 10 个缺项全部覆盖，旧“补库后停止”结论已解除；继续第二阶段。已完成原版及工具改写版差分、有限非负幅值分支的数值桥接、RVV active-lane pipeline 引理，正在闭合完整 C 函数的 VC。旧估工记录保留，不代表当前仍缺数值核心定理。所有新证明只使用进程外层 timeout，不使用 Coq timeout 战术。

> 收尾估工：已写出并编译舍入算术核心、signed conversion、完整 RVV 块及分块拼接引理。余下全域桥接仍需 bit decode/清符号与实数绝对值、阈值范围、符号恢复、NaN quiet/选择和 NEON add 两种顺序的对应，静态估计至少 1 个工作日；NEON 完整 QCP、比较器、见证与全部门禁另约 0.5–1 个工作日。收尾空目录部分重放后，按 BRIEF 对过大数值定理的明确例外交接；不再以缺库为停止理由，不引入新条件、公理或改写来回避余下目标。精确运行结果见 REPORT。

日期：2026-11-11。目标为原始 A 与最终 Bopt 的 C/QCP 整核等价性，RVV 分别覆盖 VLEN 128/256/512。当前分支 `vekto`，不提交 git，仅写本 work 目录。

已完整读取 `../BRIEF.md`、`../../E1-COMMON.zh-CN.md`（含全部追加条款），并阅读论文 handoff 及其指定的 Introduction V2、实验设计、执行规范、E1 配对审计。按 BRIEF 的较新流程，写完本计划继续；共同要求中“库缺 intrinsic，写 REQUEST 后停止”的硬性边界仍适用。

## 差异与观察关系

- A：`impl/f32-vrndne.A-neon.c`，`test_neon`，来源 SALTy-rn `be16280c7`。四 lane 主循环和 1–3 lane 尾部；以 `abs(x)+2^23-2^23` 计算舍入，`vcaltq_f32(2^23,x)` 选择大幅值输入，`vbsl` 恢复原符号。尾部读取完整四 lane，仅存有效前缀。
- Bopt：`impl/f32-vrndne.Bopt-rvv.c`，`test_rvv`，来源 optimized-rvv-kernels `80feb4564`。LMUL8 的 VLMAX 固定块循环，加一次 VLA 尾部。把输入位模式清符号，再做有符号 `<= 0x4b000000` 比较，转换 `float -> int32 -> float`，最后用 `_mu` 选择并恢复符号。
- VLMAX 分别为 32/64/128；不能沿用旧包固定 32 的证明。A 的比较方向对应 `abs(x)>2^23` 时保留输入；B 在 `abs(x)<=2^23` 时舍入。边界等号不构成明显差异，因为 ±2^23 本已为整数。
- 默认观察为数值相等或双方 NaN（COMMON-RULES 第 6 条）；不得继承旧包逐位相等的结论。新目标允许全部 binary32，包括 NaN、Inf、±0、subnormal。没有新增非 NaN 条件。
- 环境前提沿统一库：AArch64 的 FPCR RMode=RN、FZ=0、DN=0、AH=0；RVV frm=RNE。异常状态标志不属于当前输出观察。编译前提写入后续 ledger，并由门禁检查 `-ffp-contract=off` 等选项。
- 输入/输出分离使用已定 `[VEKTO-C-018]`。A 的尾部四 lane 可读范围需由合同明确（可保守使用额外三个 float padding，核对 XNNPACK 布局依据）；只做代码分析，不做特殊内存实验。

## 潜在差异与 L1

尚无本次 C/QEMU 确认的反例。优先检查 ±0、±0.5、±1.5、±2.5、2^23 邻域、subnormal、±Inf、正负 qNaN/sNaN。NaN 的潜在位差：A 的浮点加减可能 quiet sNaN，而 B 的最终 mask 为假时原样保留输入。其是否出现和具体输出要由原版差分确认；双方 NaN 不自动违反当前观察关系。不能用猜测宣布 bug 或提出排除 NaN 的前提。

若发现当前观察下的确切差异，先检查固定 XNNPACK 的调用路径和 init；有代码依据的条件标 `[VEKTO-C-候选]` 后继续，无依据则保持原目标并交监督者。真实可达差异保留原版主结果，再按 `[VEKTO-V-候选]` 流程处理。原差分 harness 只比较 RVV 与 scalar libm，不能直接充当 A/Bopt 等价性门禁。

## 复用

所有下述路径相对仓库根 `/srv/home/yuechunsun/tools/lean`：

1. 必用 `build/e2e3-workers-20261106/intrinsics-v1.5/`，已读裁定 1–26。复用 NEON 的 add/sub/abs/select/reinterpret/load/store 合同，RVV 的 load/store/vsetvl 和 `RvvModel.v` 中的 `rv_fcvt_x_f`、`rv_fcvt_f_x`、`rne_zdiv`、`f2z_rne`、`rv_and32`。目前合同不覆盖全部实际调用，详见 REQUEST。
2. 旧包 `build/qcp-kernel-framework/verification/qcp/verified/f32-vrndne/`：`proof/coq/Model.v` 的 magic-number 表达式及 `Literal.v` 的 2^23 常量引理可作参考；四 lane/尾部的证明结构可改用。旧 RVV 仍用 magic add/sub，并非 Bopt；旧 intrinsic 合同不得复制进新包。历史 README 的整核成功不等于本目标成功，历史 math-status 中的失败也不当成本次失败。
3. 已查复用图 f32-vrndne 行与说明。已读 W22 `pkg-v3/proof/check.py` 的门禁结构和 ledger 相关配置：复用合同逐字比较与变异检查、call closure、B1 扫描、witness、完整/partial 状态区分、difftest 重跑、三个 VLEN 的生成与检查布局。其私有旧 intrinsic 合同不得沿用。
4. 规则工具为仓库 `tools/rvv_ptr_lower/rvv_ptr_lower.py`，版本串 `1.18.0`；NEON 必须 `--isa neon --preprocessed --config config-neon-xc.json`。只允许工具改写，若需新 C 改写规则则按共同要求停止。策略可在包内写并编译可靠性证明。

复用节约量只能给结构估计：沿用门禁/循环证明方法可免去从零设计，粗估节约 0.5–1 个工作日；未做受控成本比较，不记作测量结果。数值桥接定理尚无可直接复用的完整证明。

## 数值桥接路线与工作量估计

补库后，先用统一库的具名数值函数定义两侧 lane 结果，再证明全 binary32 的观察关系：

1. NaN、Inf、零和 `abs(x)>2^23` 分支：分别化简选择掩码，显式处理 sNaN quiet 与符号，不要求未经授权的 payload 等同。
2. 有限 `abs(x)<=2^23`：证明 `Bminus(Bplus(abs(x),2^23),2^23)` 的结果等于整数 RNE 舍入再转 binary32。关键是 `[2^23,2^24]` 的 unit spacing、nearest-even tie、subtraction exactness 和转换结果的精确可表示性；最后处理负数舍入对称性与负零恢复。
3. 提升到四 lane / 任意 active prefix，再对应固定 VLMAX 循环和剩余尾部，不固定总长度，不选择单一 `vf=min` 来缩小合法 RVV vsetvl 行为。

粗估：补齐合同与各 VLEN difftest 由库维护方约 2–4 小时；数值桥接可能 1–3 个工作日，若现成 Flocq 引理不够则更久；整核组装与门禁约 0.5–1 个工作日。这是静态估计，未尝试证明编译，也不承诺两小时内可完成。BRIEF 允许对过大的数值定理估工后停止；本次更早已遇到明确补库边界。

## 当前决策与后续命令

先生成逐调用合同覆盖审计，写 `REQUEST-INTRINSIC.md` 和 `REPORT.md`，然后因库缺 intrinsic 停止。此处停止并非第一阶段计划审批暂停。不创建可被误认为完整证明包的占位 check.py，不运行尚缺合同的 QCP，不自行增加 intrinsic 合同、公理或数值域限制。

恢复条件：监督者提供已审核、带 SHA256SUMS 与差分证据的新统一库。随后核对新增合同，按第二阶段 a 做原版差分及必要的 L1，再做第二阶段 b。最终必须从空目录执行：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir <空目录>
```

每个 coqc 设 finite timeout 和最大 32 GiB；完整运行预计超过 2 小时则把精确命令交监督者。只有完整门禁 rc=0 才报告整核成功。
