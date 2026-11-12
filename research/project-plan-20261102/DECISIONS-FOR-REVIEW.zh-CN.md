# 待用户审核的决定（用户休息期间由监督者自行判断）

2026-11-05 起，用户休息期间：能按 LESSONS L1–L3 和已有决定清楚判断的事，我先执行，逐条记在这里，等用户起床后审核；实在拿不准的不做，列在文末的"搁置"中。

每条写明：时间、事项、我的判断与依据、已执行的动作、如何撤回。

## 已执行

| 时间（UTC） | 事项 | 判断与依据 | 已执行 | 撤回方式 |
|---|---|---|---|---|
| 11-05 09:00 | qu8-vadd 输入域（C-003） | L1 第 1 步：XNNPACK 的 init 只会产生 shift 13..30 等取值 | 让 W18 在 init 能产生的参数范围内证明 | 删除该条件，原始 A ≠ Bopt 照旧保留 |
| 11-05 09:05 | qs8-rsum/rdsum 累加溢出（C-004/C-005） | 有符号溢出是 C 未定义行为；XNNPACK 的标量参考也会溢出 | 让 W20 在"累加不溢出"的条件下证明；rdsum 的 rows 截断另按 L1 判断 | 同上 |
| 11-05 11:10 | 工具 v1.4 新增 R19：GNU `__restrict`/`__restrict__` → C99 `restrict` | 语义相同；QCP 只认 `restrict`（W19 在 vmin 上发现）；s8-vclamp 的证明前端当时用宏做了同样的替换 | 工具升级；vmin、s8/u8-vclamp、vadd 的差分测试都通过 | 回退到 v1.3 |
| 11-05 11:10 | igemm、qd8-gemm 在 harness 中失败，不是 Bopt 的 bug | W13：harness 按 VLMAX 打包权重，而 Bopt 固定用 NR8/NR16 的布局；改用正确的打包方式后，A、Bopt、改写版都通过 | 列入待证明队列 | — |
| 11-05 11:10 | qs8-rsum/rdsum 的条件改为与求和顺序无关（修订 C-004/C-005） | W20 指出"数学和不溢出"仍允许中间部分和溢出；新条件 `Init − 128·n ≥ INT32_MIN` 且 `Init + 127·n ≤ INT32_MAX`（rdsum 按每个通道、n=rows）保证任意顺序的部分和都在范围内，是简单、可审核的充分条件 | 续上 W20 | 改回原条件，或改成按 A 求值顺序的精确条件 |
| 11-05 11:10 | x32transpose 要求宽、高都 ≥ 1（C-006） | L1 第 1 步：XNNPACK 对零维张量直接跳过，不会以宽 0 调用 kernel（W21 已核实调用路径） | 续上 W21 | 删除条件；原始 A ≠ Bopt 保留 |
| 11-05 11:10 | qu8-rdsum 中 A 把 rows 截断成 int | 按 L1：如果 A 与 XNNPACK 源码逐字相同，且 XNNPACK 可能传入 rows ≥ 2^31，就是 XNNPACK 的 bug（记为 XNN-002），做 A_fixed；否则改为加 rows 上界的条件 | 让 W21 先核实，再按结果执行 | — |
| 11-05 11:10 | qs8/qu8-f32-vcvt 的 zero point 限定为 init 的参数类型范围（C-007） | L1 第 1 步：XNNPACK 的 init 函数接收 int8_t/uint8_t 类型的 zero point，不会产生 128 这样的值 | 续上 W22：在这个输入域内证明；如果仍不相等，按 L1 分析 | 删除条件 |
| 11-05 11:10 | qs8-vlrelu、qs8-vcvt 是 Bopt 的 bug（BOPT-004/005），需要修复 Bopt | W23：XNNPACK 真实 init 产生的参数（如 pm=32768、m=256）也会让 Bopt 出错，A 与 XNNPACK 标量参考一致 | 先登记；受 Codex 额度限制，修复和证明排在后面 | — |
| 11-05 11:15 | 再次修订 C-004/C-005：加上 n ≤ 2^24（rdsum 中 n = rows） | W20 R3 给出反例：kernel 先从 0 开始累加，最后才加 Init，所以从 0 开始的部分和也要在 int32 范围内。新条件取"XNNPACK 标量参考实现本身无 UB"的输入域，参考实现也是先从 0 累加、最后加 Init。附带观察：n > 2^24 时，XNNPACK 自己的参考实现和 A 都会有 UB，这是库本身潜在的未定义行为，不是 A 偏离参考语义，不登记为 bug | 续上 W20 | 回退到上一版条件 |
| 11-05 13:30 | qs8-rsum 在 C-004 下通过，启动独立复检 | W20 R5：三种 VLEN 的完整检查都通过（245 条命令，没有新增公理）；不需要修复 rows（XNN-002 只涉及 rdsum） | 复检已启动；qs8-rdsum 仍因 QCP-004 暂停 | — |
| 11-05 13:37 | Codex 额度降到 30% 储备线，守护脚本停止 W17、W18、W22 | 遵守"保留 30%"；三者当时都已完成开发闭包，正在跑最终 `proof/check.py` | 不再启动新 worker；会话 thread 已记录，可用 `codex exec resume` 续上：W17 `01a1aadc-bfa9-7cd3-a74e-89430aea92dc`，W18 `01a1aadd-3535-7a12-9f60-1822a2ec9e7e`，W22 `01a1aae6-efef-7f00-83ba-fe6a9266eeeb` | — |
| 11-05 13:40 | 由监督者代跑被打断的最终入口（f16 修复配对、qu8-vadd 修复配对、qs8/qu8-f32-vcvt 配对） | `check.py` 是确定性的 QCP+Coq 脚本，不消耗 Codex；worker 已声明不再修改受检源码。通过即算入口验证通过（worker 的最终报告和成本记录待额度恢复后补）；失败则留给 worker 续做 | 四个 16G scope，日志 `w*/supervisor-final-*.log`，结果写入 RECHECK-RESULTS | 不计入通过即可 |
| 11-05 13:40 | qu8-rsum 独立复检通过（rc=0） | — | 计为监督者复检通过的完整配对 | — |

## 搁置（拿不准，等用户决定）

| 事项 | 为什么拿不准 |
|---|---|
| x32-packw-gemm-goi：Bopt 把 NR2 尾块中的填充区写成 0，A 保留原值（W13） | 填充区算不算可观察输出，要看 XNNPACK 的 packw tester 是否比较填充区，以及后续 gemm 是否读取它。没核实之前，不确定是该修 Bopt，还是该放宽观察关系 |
| qs8-vmul 的 ±1 容差验证（R-001，W24 卡住） | 原因还没细看；Codex 额度紧张，暂缓 |
| x32transpose、qu8-rdsum：生成 NEON 侧 VC 时 QCP 崩溃（QCP-004） | 根因未定位。旧项目在 igemm/gemm 上手工把外层 do-while 改成 while 绕过了类似崩溃，但同样没有确认原因。可以试一条规则：`do S while (c);` → `while (1) { S if (!(c)) break; }`。只要 S 中没有 continue，这个改写就与原程序等价，不需要额外的入口条件。但它是否真能消除崩溃，要先做实验才知道。等用户决定，以及 Codex 额度恢复 |

## E2/E3（gpublaze，2026-11-06 起，监督者判断，待用户审核）

| 时间（UTC） | 事项 | 判断与依据 | 已执行 | 撤回方式 |
|---|---|---|---|---|
| 11-07 00:45 | W02（AVX probe）请求批准的规则和假设 | ① R17 的被调名白名单加 `_mm`：与 `__riscv_` 同理，intrinsic 不保留指针。② R20：删除预处理后单元中未被引用的顶层 `static inline` 函数，迭代到不动点。依据：内部链接且未被引用的函数没有可观察行为。③ 调用点的 `/*@ where p=&v */` 注解：只插注释，并校验 C token 序列不变，属于证明层。④ 全局 `static const` 表"内容等于初始化器"：C 语义保证，登记为环境前提。⑤ 新规则 R21：同一按值向量变量在一次调用中作为多个实参时，先拷贝到临时变量。依据：按值传参本来就是拷贝。不采用分数权限 | ①②⑤ 交给工具 worker W05，实现为 `rvv_ptr_lower` v1.5（增加 `--isa x86`），附确定性、幂等性和差分测试；W02 用 v1.5 的输出继续做，不再用自己的草稿脚本 | 规则从 v1.5 移除，回到 v1.4 |
| 11-07 00:45 | AVX 的表示方案 | 采用 W02 的方案：按值 `__m256` 用逐字段表示（8 lane，规模小，不触发 QCP-001），只对"按值入参并写堆"的情况用 shim 宏和 `where` 注解。不像 RVV 那样全面指针化，因为 XNNPACK 的 AVX kernel 通过按值的 `xnn_*` wrapper 调用，全面指针化需要改写 wrapper 的签名 | 继续 W02 | 改为全面指针化 |
| 11-07 01:10 | **用户审核（11-07）** | 用户批准 R21、`where` 注解、AVX 逐字段表示。R20 和 R17 原则上批准，前提是 v1.5 实现补上两条限制：R20 必须保留（或拒绝）带 `constructor`、`used` 等属性的函数和被取过地址的函数，并在预处理之后判断引用；R17 不能只看 `_mm` 前缀，还要确认被调函数是 `immintrin.h` 中声明的 intrinsic 或内建函数。全局常量表"内容等于初始化器"作为新增建模前提登记，写进论文的前提列表；复检时检查 `equivalent` 中表的内容精确等于初始化器 | W05 第 2 轮按此补齐；登记为 G-005 | — |
| 11-07 02:10 | 规则工具 v1.5 合入 `tools/rvv_ptr_lower`（未提交） | W05 实现了 `--isa x86`、R17（AST 确认被调函数是系统 intrinsic）、R20（保留带属性和被取址的函数）、R21（只对 x86 生效）、R22（`where` 注解，自检 C token 不变）。监督者独立复检：35 个 RVV 输入与 Keagan 清单的 blob 一致；v1.4 与 v1.5 共 308 个输出文件逐字节相同；15 个规则夹具全部通过。已知限制：QEMU 7.2 riscv64 偶发段错误，没有一次 35 个全绿的运行，单独重跑都通过，原版 ELF 也会偶发崩溃 | 合入工具；验证记录放在 `rvv-ptr-lower-20261104/validation-v1.5-*.json` | 用 git 恢复 v1.4 |
| 11-07 02:30 | W04（E3-33 s8-rmax）的反例 | 按 L1：XNNPACK 对 `batch` 没有限制，是合法输入；参考语义下 A 正确，偏离方是 XNNPACK 自己的 RVV kernel。登记为 XNN-003，修复变体登记为 V-006（改用 `_tu`，与 XNNPACK f32 模板一致）。没有加输入条件。监督者独立复现：`rvv_ta_all_1s=true` 时 9 处不一致，QEMU 默认策略下 0 处 | 写入 bug 记录和 CONDITIONS；未对外报告 | 删除 V-006 和 XNN-003 |
| 11-07 02:30 | 新规则 R23：`T v = *p++;`（以及 `x = *p++;`）→ `T v = *p; p += 1;` | C11 6.5.2.4：后缀 `++` 的值是自增前的 p，副作用在完整表达式结束前完成。适用条件：p 是普通局部变量，语句的其余部分不再出现 p，语句是复合语句的直接子语句。NEON A（XNNPACK 原版）里有这种写法，QCP 2.1.4 不接受 | 交给 W05 实现为 v1.6 | 撤回规则 |
| 11-07 02:30 | 公理白名单新增 `CNotation.rvalue_expr_equiv` | QCP 自己的 C 语义参数，与已有的 `CNotation.*` 同类，属于 QCP 的信任基础 | 暂时接受，列入用户审核 | 从白名单移除 |
| 11-07 02:30 | **隔离漏洞（监督者失误）** | worker 启动时用 `--add-dir <仓库>`，在 acceptEdits 模式下 Write/Edit 工具可以写整个仓库（沙箱只管 Bash）。W04 曾误写 `build/qcp-kernel-framework/.../qs8-rsum/spec.c`，已自行恢复，git 状态干净 | 改为只用 Read 权限规则授权读仓库，写入只限 `work/`，已实测。W02、W03 的当前运行仍是旧设置，结束后检查 git 状态 | — |
| 11-07 02:35 | **用户授权监督者自行判断 R23、`rvalue_expr_equiv`、XNN-003/V-006** | ① R23：批准。依据是 C11 6.5.2.4；工具只在 p 是普通局部变量、且在语句中只出现一次时改写，否则拒绝；要求带 QEMU 差分测试。② `CNotation.rvalue_expr_equiv`：批准加入白名单。它是 `Parameter`（未解释的符号，不附带任何性质），不是 `Axiom`。依赖它的结论对它的任何取值都成立，不会引入矛盾。以后白名单只自动接受 QCP 的 `Parameter`；遇到新的 `Axiom`，一律上报给用户。③ XNN-003/V-006：维持判断。输入合法，偏离方是 XNNPACK 的 RVV kernel；修 B，不加输入条件；原始的 A ≠ B 作为 E3 发现保留 | 定稿，以后按此执行 | 撤回对应条目 |
| 11-07 04:10 | 规则工具 v1.6（R23）合入 `tools/rvv_ptr_lower`（未提交） | 监督者独立复检（`build/e2e3-workers-20261106/rechecks/w05-v16`）：45 个规则夹具全部通过；v1.5 和 v1.6 在 35 RVV + 40 NEON 上各跑一遍，284 个文件逐字节相同，6 个 kernel 有差异，每个都有 R23 事件，没有意外差异；目标 `s8-rmax-neon-u32-acc2` 的 QEMU 差分通过，负控（删掉 `input += 1;`）被抓住；读过 R23 代码，条件与已批准的口径一致。变体测试和全量 QEMU 差分只有 worker 的日志，没有重跑 | 合入；仓库原 v1.5 备份在 `rechecks/w05-v16/repo-v15-backup` | 用备份恢复 v1.5 |
| 11-07 04:10 | v1.6 拒绝 4 个原本"原样通过"的 kernel（RVV `f32-gemm-minmax`、`f32-igemm-minmax`，NEON `f32-maxpool`、`f32-argmaxpool`） | 接受拒绝。这些 kernel 里的 `*p++` 出现在多声明符、调用实参或三元运算分支中，以前只是原样留在输出里，并没有被证明能进入 QCP。E1 的包各自记录了所用工具版本，不受影响。扩展规则 R23b（调用实参、多声明符）等到 E2/E3 有目标确实需要时再做；三元运算分支需要另外设计 if-conversion。保持"不满足条件就拒绝"，不改成原样放行 | 写入 W05 的 APPROVAL.json | 改为批准 R23b |
| 11-07 04:40 | **用户决定（11-07）：intrinsic 不需要 C 实现及其证明** | 用户原话："intrinsic 我从来没说必须要有 C impl 解释吧？intrinsic 只要是 reusable 便于审计的就可以"。监督者据此把调用闭包门禁改为：被调函数要么有证明过的函数体，要么是来自共享 intrinsic 合同库的 intrinsic。为防合同空洞或写错，加三条落实要求：每个 ISA 一个共享合同库并记录 sha256；合同写成"输出 lane = 具名 Coq 函数(输入 lane)"的函数式（不能写 False 或松散的存在式）；每个具名函数对真实指令做差分测试。XNNPACK 的 `xnn_*` wrapper 和 static inline 函数不算 intrinsic，仍要证函数体。W02 提的 `f32_to_bits` / `bits_to_f32` 信任基问题因此消解：它们按 intrinsic 合同处理 | 更新 `build/e2e3-workers-20261106/COMMON-RULES.zh-CN.md`（旧版备份 `.bak-20261107`）；W02、W03、W04 下一轮恢复时通知 | 恢复旧门禁 |
| 11-07 05:00 | **用户决定（11-07）：QCP 的 do-while 崩溃不设计工具规则，改为人工审核的兼容改写** | 已确认受阻的有 4 个：E1 的 x32-transposec、qu8-rdsum、qs8-rdsum（NEON 侧，QCP-004/C-005），E2/E3 的 s8-rmax HVX（W03）。E1 源码中有 17 个 NEON 文件、7 个 RVV 文件含 do-while，后面可能还会增加。流程：worker 只提交补丁，`impl/` 保留原版；每个补丁附一句等价理由和 QEMU 差分；监督者预审后交用户签字；论文单列为"人工审核的兼容改写（绕开 QCP 崩溃，不是修复）"。如果受阻案例超过五六个，再做成工具规则，已审过的补丁作为规则的测试用例 | 更新 COMMON-RULES；W03 下次恢复时按此执行；DECISIONS"搁置"栏的 QCP-004 一项按此处理 | 改回工具规则方案 |
| 11-07 05:20 | **用户批准公理白名单（11-07）** | 5 个 Coq 标准库公理（classic、functional/propositional extensionality、sig_not_dec、sig_forall_dec）和 QCP 的 C 语义公理（`eval_addr_expr_congr`、`LE_arrow_field_congr`、`RE_addr_of_congr`、`Snaive_C_Rules64.eval_addr`、`addr_of_LE_var_not_zero`），以及 QCP 的 Parameter。监督者的相容性论证：取 `rvalue_expr_equiv` 恒真、`eval_addr_expr` 恒为 1，上述 QCP 公理全部成立 | 统一白名单 `build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt`（sha256 `46d3357c…`），所有新包使用 | — |
| 11-07 05:20 | **用户决定 HVX 范围（11-07）：best effort，整数类优先，浮点能做就尝试；允许 W03 联网** | 用户允许下载后，监督者获取 Debian qemu-user 11.1.3：支持 hexagon v68–v73；实测 v73 整数 HVX 正常，qf32 指令报 illegal instruction（QEMU 未实现 HVX qfloat），且没有 v79/v81。浮点 HVX 因此没有可执行的差分对象 | `launch.sh` 增加按 worker 开启的 WebFetch/WebSearch（`ALLOW_WEB` 文件），W03 已开启，Bash 网络仍在沙箱内；QEMU 11 哈希记入 `DOWNLOADS.sha256` | 删除 `ALLOW_WEB` |
| 11-07 05:30 | **用户采用方案 (b)（11-07）：平凡转发的 `xnn_*` wrapper 进合同库** | 条件：在预处理之后，由脚本机械检查函数体恰好是一条形参按原顺序的 intrinsic 调用（不能有常量、类型转换、实参调换），检查写进 `check.py` 门禁，头文件 sha256 记入 ledger；其余 wrapper 照常证明函数体。已向用户说明：能否因此去掉 R24 尚未确定，要由 W02 实测；信任基础的增量只是"单条转发 wrapper 的合同 = intrinsic 合同" | 更新 COMMON-RULES；W02 下一轮先实测 `xnn_storeu_f32`，R24 暂缓审批 | 回到方案 (a) |
| 11-07 08:10 | W03 的 H7（"UB 精化"）改为 bug XNN-004 加修复变体 V-007 | 按 L1：负最大值是合法输入，原版 `xnn_reduce_max_s8` 返回 float 再赋给 int8_t，越界转换是 UB，偏离方是 XNNPACK。改变语义的改写不能作为通用工具规则（规则工具只做保持语义的改写），所以登记为程序变体，与 XNN-003/V-006 同样处理：被证的是修复版，原版不声称等价。H7 在最终包里改成 `manual-rewrites/` 形式的修复补丁 | 写入 bug 记录和 CONDITIONS；未对外报告 | 删除 XNN-004/V-007 |
| 11-07 08:12 | **E2 启动（用户 11-07 同意"现在启动"）：冻结 5 个 op 及目标范围** | x8-lut：RVV + HVX（必做，HVX 主要成功例子）；qs8-vprelu：RVV + HVX（尝试，唯一满足严格条件，单独标注）；f32-ibilinear：RVV + HVX（best effort，源是 SSE 不是 AVX，需说明）；f32-velu、f32-vsigmoid：只做 RVV（HVX 除法是近似的 `fast_inverse`，qf32 没有可执行对象）。生成规则：目标由 worker 新写，逐操作沿用 x86 源的算法（同常数、同顺序、同 FMA 选择），使源 ⇔ 目标逐位相等；差分测试后冻结 sha256，记录生成尝试次数和失败原因；冻结后适配 QCP 仍只能走规则工具。本轮不测性能。intrinsic 合同各 worker 按 ISA 分文件写，监督者之后合并为共享库 | 公共说明 `build/e2e3-workers-20261106/E2-COMMON.zh-CN.md`；启动 W06–W10（W06–W08 允许只读联网） | 停止对应 worker |
| 11-07 08:20 | **用户授权监督者自主运行（11-07）** | 用户原话："后面我就不管你了……你后面就自己盯着点，然后有些跑完了就自己加新的 worker，额度应该够"。监督者据此：复检并审批完成的 worker，按计划自行启动新 worker（XNN-003/004 同类排查、合同库合并、E3 扩充），保留 85% 额度软上限和"同时 8–10 个"的规模。仍需用户的事项（新 Axiom、补丁签字、对外报告、削弱规格或缩小声明）记入 `PENDING-USER.zh-CN.md`，不阻塞其他工作 | 新监视脚本 `build/e2e3-workers-20261106/watch.py`（结束 / 做完但进程未退出 / 卡住 都会唤醒） | 用户收回授权 |
| 11-07 08:46 | 新规则 R27：删除空 asm（`XNN_FORCE_REALIZATION`） | 模板为空、无输出、只有输入操作数、无 clobber 的 asm 不改变 C 可见状态；XNNPACK 在非 GNUC 下本来就把该宏定义为空。影响 f32-velu、f32-vsigmoid 等 AVX2 源 | 排在 W05 的 v1.7 之后实现（v1.8）；W09 先做 RVV 侧 | 撤回规则 |
| 11-07 08:46 | W08、W09 的候选条件 C-008、C-009 | 都按 L1：条件只排除 XNNPACK 调用路径上不可达的输入，原始反例或差别保留。因为属于缩小 ukernel 层输入域，列入 PENDING-USER 等用户最终确认，worker 先按条件继续 | 登记 CONDITIONS | 用户否决时撤回 |
| 11-07 08:46 | W07 qs8-vprelu：条件 C-010（zero point 在 int8 内），HVX 不做 | C-010 由 XNNPACK `tensor.c` 的 `check_zero_point` 直接支持，不缩小 XNNPACK 可达域，所以不列入 PENDING-USER。HVX：算法含 fp32 乘法和 magic-bias 舍入，没有整数路径，qf32/IEEE sf 不可执行 | W07 恢复，做完 RVV 侧全部证明 | — |
| 11-07 09:55 | **每周额度成为约束：暂缓新开 worker** | 09:52 时每周额度 32%（08:15 为 24%），约每小时 5%；照此速度约 23:00 UTC 用完，而重置在 11-09 02:00。5 小时窗口只有 33%，不是瓶颈。规则：每周额度超过 70% 不再新开 worker，超过 85% 不再恢复已有 worker（正在跑的让它跑完本轮）；用完前要留出余量，因为监督者自己也用同一额度，且 vegeta 恢复后 E1 还要用。XNN-003/004 同类排查（原定 W11）暂缓到有余量时；用户 11-07 确认此规则 | 未启动 W11；W04 完成后不补位 | 用户放宽 |
| 11-07 10:20 | W04 审批：E3-33 s8-rmax（NEON 原版 ≡ RVV 修复版 V-006）完成 | 监督者独立复检 rc=0，10 门禁、96 模块，公理在标准白名单内；spec 覆盖全部 int8 输入。接受 RVV load/归约合同中"尾部 lane 存在某值"的写法（tail-agnostic 的忠实刻画） | APPROVAL.json；CONDITIONS 的 V-006 更新 | — |
| 11-07 10:20 | 规则工具 v1.7（`--isa hvx`、R25、R26）合入（未提交） | 监督者复检：73 夹具通过；对 v1.6 的 RVV/NEON 输出在版本串归一化后全部相同。v1.7 的决策项：wrapper 当作操作不内联——HVX 的 `xnn_loadu_s8`（`*((HVX_UVector*)p)`）、`xnn_set1_s8`、`xnn_reduce_max_s8` 都不满足方案 (b) 的"单条 intrinsic 转发"条件，要证函数体，函数体里有按值向量参数，需要 F1–F3（与 W02 的 R24 是同一问题）；F1–F3 等 W02 的实测结果再定。R26 维持严格（不接受 `signed char` 空格拼写）。其余（Q6 宏只接受平凡转发、解析标志、向量类规范化、R25 保守性）接受 | 合入；v1.6 备份在 `rechecks/w05-v17/repo-v16-backup`；W05 下一轮做 R27 | 用备份恢复 |
| 11-07 10:56 | **用户要求：提交不加 Claude 署名，并改写旧提交（11-07）** | 用 `git filter-branch --msg-filter` 只删除 8 个 vekto 提交中的 `Co-Authored-By: Claude` 行，树、作者、提交者和日期逐条核对一致；规则写进 AGENTS.md（根目录已提交 `6e01da9c5`，3 个 worktree 未提交）；用户确认后 force-push（`--force-with-lease`，原远程 `9e395a39e` → `6e01da9c5`） | 本地备份分支 `backup/vekto-before-attribution-rewrite-20261107`；vegeta 恢复后其本地 vekto 需重置到新历史 | 从备份分支恢复 |
| 11-07 12:10 | 规则工具 v1.8（R27 删除空 asm）合入（未提交） | 监督者复检：99 夹具通过；对 v1.7 的 RVV/NEON 输出归一化后全部相同；W09、W10 的实际 x86 源用 `--isa x86` 都 rc=0。条件变体和 x86 宿主差分只有 worker 日志 | 合入；v1.7 备份在 `rechecks/w05-v18/repo-v17-backup`；通知 W09、W10（work/ 下的通知文件，下一轮正式发送） | 用备份恢复 |
| 11-07 13:36 | x86 按值向量的前端问题：批准 R28、R29、R30（W10 提出） | R28：hex-float 字面量改为精确十进制（读回同值）。R29：把纯调用从实参中提升到语句前的临时变量（C 实参求值顺序本就未指定，纯调用提前不改变结果；写内存的调用不提升）。R30：`where` 注解推广到纯向量 callee（只插注释，token 自检）。W10 实测"提升 + where + 合同归还实参"能让 QCP 通过。X-P/R24 暂缓。另：析取形 VC 不需要额外信任（证一支即证析取）；比较器 `bits32` 按 intrinsic 合同处理 | W05 v1.9；W10 恢复，先做合同库/spec/见证，R29/R30 前用探针 | 撤回规则 |
| 11-07 16:35 | 终止 W06 的 AVX2 整核 QCP（3.5 h、57 GB、无进展，未加 timeout） | 违反"进程清理"规则；与 W07 的整核长挂同类。留通知：qcp 必须加 timeout，先小单元诊断，先把 RVV 侧并入 v2 包 | `w06-e2-x8lut/work/SUPERVISOR-NOTICE-qcp-hang.md` | — |
| 11-07 16:55 | 规则工具 v1.9（R28/R29/R30）合入（未提交） | 监督者独立复检（`rechecks/w05-v19/`）：150 夹具通过；RVV/NEON 回归归一化后只有 3 个含 R28 事件的 kernel 的 6 个文件不同，15 个字面量逐个 Decimal 核对精确；3 个 x86 kernel 输出 sha256 与 worker 一致。W05 决策项 1–8 照实现批准（不精确字面量拒绝、不替用户选舍入） | 合入；v1.8 备份 `rechecks/w05-v19/repo-v18-backup` | — |
| 11-07 16:55 | **批准 X-C（x86 向量出参化，含 R24），交 W05 做 v1.10** | 三个独立证据：W10 测得按值 struct + `where` 形式符号执行超线性（K=60 约 811 s，整核 1 h 未完成），出参形式整核 633 s CPU；W07 测得 flat 形式每 4 条语句 ×3，且 R30 的"返回实参"合同对 int 失败；W02 测得写堆的按值向量形参无论有无函数体都残留 undef cell，const 指针形参残留 0。与 RVV 侧 R22 的出参化同构，纯语法变换，不改语义，不缩小输入域。R30 在 x86 开 X-C 时关闭 | `w05-tool-v15/MSG-07.md`；W05 run07 | — |
| 11-07 16:55 | W07（qs8-vprelu）：check.py 9 阶段 8 过，只差 `avx2_vc`；接受非空性见证依赖 params 联合体的 C 布局（字段 k 在 `params_pre + 4k`） | QCP 把 `eval_addr_expr` 留成抽象参数，没有字段地址互异的公理；该前提只用于见证、不进入等价性证明，且就是真实 C 布局。作为显式前提记在 ledger，不加公理。W07 暂停，等 v1.10 再恢复（避免空等消耗额度） | `w07-e2-qs8vprelu/ledger.json` | 若用户认为见证必须无前提，需要往白名单加一条 QCP 布局公理（要用户批准） |
| 11-07 18:30 | W06（x8-lut）：RVV 侧并入 v2 包，VLEN 128/256/512 各 55 义务 Qed，check.py rc=0（passed=false，AVX2/HVX/equivalent 闸门未建）；批准 R23b（`*a++ = *b++;` → `*a = *b; a++; b++;`），随 v1.10 由 W05 实现 | 两次自增只改指针变量，赋值用旧值，任何合法求值顺序结果相同；a、b 必须是不同标识符。接受 AVX2 档作源（AVX-512 档不在范围内，偏离说明保留）。W06 恢复做不依赖工具的部分：出参形式 x86 合同库、spec/observation 定稿、bridge、见证、数学核 | `w06-e2-x8lut/MSG-02.md`；`w05-tool-v15/work/SUPERVISOR-NOTICE-r23b.md` | — |
| 11-07 19:45 | W05 变异测试内存失控（scope 101 GiB）：kill 3 份旧 mutants 运行和不终止的 mut_11 进程（43/40/19 GB），保留当前运行 | 变异体不终止是"被咬住"的一种，但需要 timeout 和内存上限；要求把 TIMEOUT/OOM 算作 BITES 并单列 | `w05-tool-v15/work/SUPERVISOR-NOTICE-mutant-mem.md`；scope 降到 5 GiB | — |
| 11-07 19:55 | W06：出参形式 x86 合同库（差分 385 503 例 0 不一致）、spec/observation/bridge 定稿、`equivalent` 8 义务 Qed、见证、AVX2 数学核与策略 17–21 Qed；check.py 空目录 rc=0（只覆盖 RVV、equivalent、见证）。采用条件 C1–C3 → CONDITIONS C-011/C-012 | 三条都是 XNNPACK 自身保证：`XNN_EXTRA_BYTES`（公开 API 文档要求调用者多分配）与 `xnn_allocate_simd_memory` 的 64 字节对齐；无条件时只是 UB，不是输出不等。W06 本轮残留一个 `find /` 导致 LINGER，已停 scope；W06 停到 v1.10 合入 | CONDITIONS C-011、C-012 | 若用户希望这类"XNNPACK API 约定"也逐条签字，可回看 C-010/C-011/C-012 |
| 11-07 20:55 | W08（ibilinear）：check.py 9 门禁通过（RVV VLEN 128/256/512，482 义务，白名单内；见证；intrinsic 差分），只差 SSE 侧调用闭包，等 v1.10。采用 W08 的 C-009/C-010 → C-013、C-014；接受 gates.py 去掉 `Require … .` 句子后再扫禁词（Print Assumptions 门禁仍是最终把关）。C-008 仍待用户 | 停掉 scope（2 个 coqc 已跑 4 小时，`dev/try.py` 残留）；W08 停到 v1.10 合入 | CONDITIONS C-013、C-014 | C-008 |
| 11-07 21:40 | **W02 审批（有条件）：E3-22 f32-vlrelu NEON u8 原版 ≡ AVX u16 原版，整核等价，无反例** | 监督者独立复检（`rechecks/w02-e3-22/`，空目录，32 jobs）rc=0，7 门禁 true；白名单条目与 STANDARD 一致。待审项裁定：R24 并入 X-C；R25 由 R29 取代（NEON 开 R29 留待 v1.11，需 NEON 回归）；`--isa x86neon` 不采用；XNNPACK 头桩逐行对原文接受；`batch/4+3` 采用为 C-015。"有条件"是因为包用 worker 本地工具副本 1.6.0+R24+R25，需在 v1.10（+NEON R29）合入后用统一工具重生成并重跑 | `w02-avx-probe/APPROVAL.json`；CONDITIONS C-015 | — |
| 11-07 22:10 | **用户确认 C-008、C-009（11-07）；取消额度限制** | C-008 是设计上的妥协（建模限定，无反例）；C-009 按 L1 解决（XNNPACK 恒设 beta=1）。用户："现在不需要考虑限额了"，70%/85% 规则作废 | PENDING-USER、CONDITIONS 更新 | — |
| 11-07 22:20 | **用户决定：worker 推理级别改为 high（11-07）** | 之前 launch.sh 未传 `--effort`，worker 继承环境 `CLAUDE_EFFORT=medium`。现在默认 `--effort high`（可用环境变量 EFFORT 覆盖），meta.json 记录 effort；对正在跑的 W09、W10 不生效，下次恢复时生效 | `launch.sh`（备份 `launch.sh.bak-20261107b`） | 把 EFFORT 默认值改回 medium |
| 11-07 22:35 | **用户批准扩到 12 个 worker；放宽验证器限额；共享证明指南** | worker cgroup 128G→256G（W09、W10 当场改），coqc/整核 QCP timeout 最多 7200 s，单 coqc 32 GiB、整核 QCP 96 GiB；watch.py MEM 报警 200 GiB、HUNG 150 min。新增 `PROOF-GUIDE.zh-CN.md`（6 个参考包索引、已知坑、推荐流程）和 `E3-COMMON.zh-CN.md`；指南 D' 节裁定包间不一致：x86 新包用 v1.10 X-C + W10 数组字段合同，合同后置用直接函数式，工具版本以仓库为准。新开 W11（XNN-003/004 兄弟排查）、W14（E3-09 f32-rmax NEON↔RVV）；W12、W13、W15、W16 与恢复 W05–W08 等 v1.10 合入 | `launch.sh`、`COMMON-RULES`（备份 `.bak-20261107b`）、`watch.py`、各 BRIEF | 改回旧限额 |
| 11-07 22:45 | 规则工具 v1.10（X-C：x86 出参化 + R24）合入（未提交） | 监督者复检（`rechecks/w05-v110/`）：194/194 夹具；RVV/NEON 回归对 v1.9 归一化后 0 差异；5 个 x86 kernel 输出 sha256 与 worker 一致。W05 决策项 1–8 照 MSG-08 裁定 | 合入；v1.9 备份 `rechecks/w05-v110/repo-v19-backup` | 恢复备份 |
| 11-07 22:50 | **12 个 worker 并行**：恢复 W05（v1.11：R23b、R33、NEON 开 R29）、W06（AVX2 用 v1.10 + HVX 合同）、W07（AVX2 段）、W08（SSE 侧）；新开 W12（E3-34 vclamp NEON↔AVX2）、W13（E3-01 vtanh NEON↔FMA3）、W15（E3-36 vcopysign NEON↔AVX↔HVX）、W16（E3-25 qs8-f32-vcvt NEON↔AVX2）；加上在跑的 W09、W10、W11、W14。全部 effort=high、cgroup 256G | 各 MSG/BRIEF | 停对应 scope |
| 11-07 22:55 | **W11 第 1 轮：XNN-003 扩大，XNN-004 修正** | XNN-003 同款（RVV 累加不带 `_tu`）：s8/u8 全部 6 个 rminmax RVV kernel + f16 的 6 个均有最小反例（`rvv_ta_all_1s=true`，VLEN 128/256/512），9 个是 RISC-V 实际注册项；f32 rminmax 用 `_tu` 不受影响；尾部全 1 会覆盖已累计 lane，所以 u8 rmin 也出错（修正 XNN-003 记录）。范围外：f32/f16-f32acc/qs8/qu8 rsum 的 6 个注册 RVV kernel 单点检查同样出错（NaN 或错误和）。XNN-004：只有 `xnn_reduce_max_s8` 受影响（s8 rmax、rminmax），batch=1、output[0]=-128 即触发。监督者读源码核对了 rsum、u8-rmin 的机理。W11 恢复做 RVV 全库扫描（MSG-02）。bug 记录待全库扫描后合并；不对外报告 | `w11-bug-siblings/work/REPORT.md`、`MSG-02.md` | — |
| 11-07 22:58 | W10 内存 218 GiB（3 代 check.py 并行，单个 coqc 78 GB）：cgroup 临时提到 320 GiB，不 kill，留通知让它自己清理多余运行、拆分超过 32 GiB 的 coqc 文件；watch.py MEM 报警 230 GiB | 防止 OOM 杀掉正在跑的证明；W10 还没收到新规则 | `w10…/work/SUPERVISOR-NOTICE-mem.md` | 改回 256G |
| 11-07 23:05 | **W11 第 2 轮：XNN-003 升为一族（8 模板、26 文件、15 注册项）**；更新 research/bugs 的 XNN-003（家族补充节 + 索引行）与 XNN-004（补充节） | 新增 14 个求和类 kernel（f32/f16-f32acc rsum、rsum2，qs8/qu8 rsum）均有最小反例，经 sum、mean、sum_squared、qd8 转换行和可达；`_tu` 修复 0 不一致；排除项见 W11 §6.2（文本级扫描，可能漏别名/宏）。不对外报告 | `research/bugs/xnnpack/XNN-003…`、`XNN-004…`、`research/bugs/README.zh-CN.md` | 回退补充节 |
| 11-07 23:08 | 新开 W17（E3-33 扩展：s8/u8 rminmax 其余 5 个 kernel，原版反例 + `_tu` 修复版证明，复用 W04 包），补 W11 完成后空出的位置，维持 12 个并行 | 把 XNN-003 族的修复做成"可证明"的结果 | `w17-e3-rminmax-family/BRIEF.md` | 停 scope |
| 11-07 23:10 | W15（vcopysign）提前停在工具缺口：G1（`__assert_fail` 不算不纯）、G5（R33 扩展：删除不再引用的系统头辅助 record）、G3→R34（HVX 浮点字面量位双关改整数字面量）批准并转 W05；G4 不立规则（x86 统一走预处理）。W15 恢复做 NEON 侧证明、AVX/HVX 合同库 | 工具缺口不是停下的理由，NEON 侧可推进 | `w05…/work/SUPERVISOR-NOTICE-v112-queue.md`、`w15…/MSG-02.md` | — |
| 11-08 00:50 | W14（f32-rmax）发现的工具缺口批准为 R35（`for` 逗号增量移入循环体末尾，体内有 `continue` 则拒绝）、R36（整数裸循环条件改 `!= 0`，绕开 QCP 32 位截断缺陷），转 W05 v1.11/v1.12 队列；W14 报告里的"R33/R34"编号与已有规则冲突，改号 | 两条都是 C 语义下的恒等改写；R36 的必要性有最小复现 `dev/q/c/c6.c` | `w05-tool-v15/work/SUPERVISOR-NOTICE-v112-queue.md`、`w14-e3-f32rmax/work/SUPERVISOR-NOTICE-r35-r36.md` | 从队列删除这两条 |
| 11-08 02:05 | **QCP 缺陷 B1**（W13、W15 独立报告：按值结构体形参 + `where v=&x` 调用后 Require 原子残留，VC 左端可能自相矛盾、空真可证）：(1) 批准 NEON（及 HVX）启用 X-C 出参/指针形参形式，转 W05；(2) 新开 W18 审计 B1 的精确触发条件、逐包排查已批准/在做的包，并对 E3-33、E3-22 做"错误规格必须失败"的负对照；(3) E3-33 批准状态标"审计中"，结果出来前不撤回也不引用为新证据；(4) W15 停在 B1 上，scope 已停，等工具 | 空真 VC 不能当作 C 语义正确性的证据；W04 曾记录相反现象（实参被消耗），需要实测区分 | `w18-qcp-byvalue-audit/BRIEF.md`、`w04-e3-s8rmax/APPROVAL.json` notes、`w05-tool-v15/work/SUPERVISOR-NOTICE-v112-queue.md` | 撤销 W18；删 notes |
| 11-08 02:20 | W10（E2 f32-vsigmoid AVX→RVV）交包：worker 的 final 运行 rc=0（287 PASS），无新增条件。监督者从空目录独立复检；第 1 次 rc=1，原因是包把 `../target-gen/` 冻结副本放在包外，不自足。复检目录补上该副本后重跑（打包缺陷，交包时要求 W10 把冻结副本移进包内） | 复检是批准前提 | `rechecks/w10-final/` | — |
| 11-08 02:20 | 新开 W19：E3-03 f32-vexp NEON↔FMA3（HIGH，未做），补 W10 的空位。复用 W13 的 rational 家族资产；NEON 单元等 NEON X-C | 从未做的 HIGH 对里挑；E3-14 依赖 E4，放后面 | `w19-e3-vexp/BRIEF.md` | 停 scope |
| 11-08 02:45 | W17（s8/u8 rminmax 全家 5 个 kernel）交包：原版 RVV 在 `ta_all_1s` 下与 NEON 不等价（QEMU 差分 13504 例，作为主结果保留），`_tu` 修复版与 NEON 原版证明相等，worker 自跑 5 个包均 rc=0。监督者开始从空目录独立复检，已删除复制过来的 .vo。**批准要等 W18 的 B1 审计结论**，因为 NEON 侧沿用了 W04 的 `where a=&x` 形式 | 复检是批准前提；B1 可能让 NEON VC 空真 | `rechecks/w17-final/` | — |
| 11-08 02:45 | 新开 W20：E3-34 s8/u8-vclamp NEON↔AVX2（精确整数、手写 kernel，预期相等），补 W17 的空位 | E3-14 的结果可以预见是"算法不同、不等价"，价值低，所以先选干净的正例 | `w20-e3-s8vclamp/BRIEF.md` | 停 scope |
| 11-08 03:05 | W13（vtanh）第 1 轮停在 B1（NEON）与 FMA3 源码被工具拒绝（G1/G5/G4/G3）上。已完成：lane 桥 `tanh_lane_bridge` 和 lane 差分。scope 已停，等 W05 的 NEON X-C 和 v1.11/v1.12 后再恢复。恢复时要求核实 x86 MUL 的 412 条偏差是否全部来自 NaN 操作数交换 | 不能在空真 VC 上继续；偏差未逐条核实不能放进门禁 | `w13-e3-vtanh/work/REPORT.md` | — |
| 11-08 03:05 | 新开 W21：E3-10 f32-rmax NEON↔AVX，复用 W14 的 NEON lane 资产，补 W13 的空位。先做差分、x86 和 lane 层，NEON 单元等工具 | 和 W14 互补，NaN 语义可作对照 | `w21-e3-f32rmax-avx/BRIEF.md` | 停 scope |
| 11-08 03:30 | W05 交来 v1.11（R23b、R33、NEON 开 R29、HVX 向量 store 规则 R37；sha256 `2d3b75bb…7ba`）。W05 自己的结果：规则夹具 271/271，变异 52/52 咬住，限额已加。监督者开始独立复检（规则夹具、RVV/NEON 回归、x86 5 核，与 v1.10 比较），通过后合入。同时恢复 W05 做 v1.12，只含 NEON/HVX 的 X-C，最高优先级；R34–R36、G1、G5 推到 v1.13 | B1 挡住了 5 个 worker；把 X-C 单独发版，最快解锁 | `rechecks/w05-v111/`、`w05-tool-v15/MSG-09.md` | 停 W05 run09 |
| 11-08 03:40 | W21（E3-10 f32-rmax NEON↔AVX）第 1 轮：原版只在 NaN 输入上不等价（`Cex.v` 两个最小反例，`vm_compute` 证明），无 NaN 条件为候选；阻塞在 G-R24w（R24 拒绝在函数体内写入按值向量形参）和 NEON X-C 上。G-R24w 批准，并入 v1.12 的 X-C 家族（形参改为 const 指针，函数体开头做局部拷贝）。W21 等 v1.12 后再恢复 | 按值形参本来就是拷贝，改写不改语义 | `w05-tool-v15/work/SUPERVISOR-NOTICE-v112-queue.md` 第 9 条 | 删除该条 |
| 11-08 03:42 | 新开 W22：E3-23 f32-qs8-vcvt NEON↔RVV（HIGH），补 W21 的空位。RVV 一侧不受 B1 影响，可以先证 | 让空位做不被阻塞的工作 | `w22-e3-f32qs8cvt/BRIEF.md` | 停 scope |
| 11-08 04:20 | **批准 W10：E2 f32-vsigmoid AVX→RVV**，这是第一个完整的 E2 源→目标证明，无新增条件。复检从空目录运行，rc=0，286 PASS，门禁集合与 worker 的运行逐项相同。包里没有 B1 形状的调用 | 复检通过且规格审查无问题；包外引用 `../target-gen/` 列为后续修复项 | `w10-e2-f32vsigmoid/APPROVAL.json`、`rechecks/w10-final/` | 撤回 APPROVAL |
| 11-08 04:40 | W19（E3-03 f32-vexp NEON↔FMA3）第 1 轮：原版只在 NaN 上不等价（FMA3 和 scalar 的钳位把 NaN 变成 vm127，exp(NaN)=+0.0；NEON 输出 NaN）。按 L1–L3 判断，C1（无 NaN）**不采用**，条件结果改为 A ≡ B_fixed（换操作数顺序），C2（尾部 OOB 3 个 float，依据 XNN_EXTRA_BYTES）采用。登记 XNN-005 候选，新开 W23 做兄弟排查。W19 等工具（v1.12 NEON X-C，v1.13 x86 R31/G5） | 测试器明确要求 NaN 参考值对应 NaN 输出；scalar 也输出 0 是反方证据，因此"是不是 bug"等排查完交用户 | `research/bugs/xnnpack/XNN-005-f32-vexp-nan-clamp/`、`w19-e3-vexp/MSG-02.md`、`w23-nan-clamp-siblings/BRIEF.md` | 删除 XNN-005 候选；停 W23 |
| 11-08 04:42 | **规则工具 v1.11 批准并合入仓库**（`rvv_ptr_lower.py` sha256 `2d3b75bb…7ba`，config `ff9fd63f…adce`）。监督者复检：规则夹具 271/271；回归输出与 W05 逐字节相同（确定性）；与 v1.10 相比，只有预期的 20 个 NEON R29 kernel 和 RVV gemm/igemm（R23b）变化；x86 五核与 v1.10 逐字节相同。语义证据沿用 W05 的 QEMU 差分 | 复检通过；变化范围与规则说明一致 | `rechecks/w05-v111/`、`w05-tool-v15/APPROVAL.json`；备份 `rechecks/w05-v111/repo-v110-backup/` | 用备份恢复 |
| 11-08 04:42 | 钉住 v1.10 的已批准包（W10 等）复检时设 `VEKTO_TOOL_DIR=rechecks/w05-v110/tool`（与 v1.10 逐字节相同）；新包一律用仓库当前版本 | 包的 ledger 固定了工具的 sha256 | — | — |
| 11-08 04:46 | W17 五个包（s8-rmin、s8-rminmax、u8-rmin、u8-rmax、u8-rminmax）由监督者从空目录独立复检，已删除复制来的 .vo：5/5 `passed=true`，12 道门禁全部为 true，含 original_counterexample。**批准仍等 W18 的 B1 结论** | 复检通过；NEON 侧使用 `where a=&x` 形式 | `rechecks/w17-final/` | — |
| 11-08 04:46 | 账户用量限额在约 04:30Z 打断了全部 worker（重置时间 04:40Z）。已退出的 W14、W16、W20、W23 用 `RESUME-LIMIT.md` 恢复；其余 8 个的进程还活着，后台作业一完成就会自行继续，持续不动的由监视器以 LINGER 报出。另外杀掉了 W09 两组失控进程：无 timeout 的 coqc 跑了 10 小时，一个探针管道卡了 15 小时 | 用户：限额已重置，继续 | `RESUME-LIMIT.md`、`w09-e2-f32velu/work/SUPERVISOR-NOTICE-killed.md` | — |
| 11-08 04:52 | watch.py：当最后一个 result 是用量限额错误、且 scope 里仍有 qcp/coqc/timeout/qemu 作业时，不报 LINGER，因为 CLI 会在后台作业完成后自行唤醒。撤掉之前对 W05/W06/W07 的手工抑制 | 限额中断后的误报 | `watch.py` limit_wait | 删除该函数 |
| 11-08 05:05 | **W18 B1 审计完成**：用 20 个最小复现刻画了 B1（被调函数 Require 含堆原子，或 Ensure 重述结构体字段时，调用后同一地址出现两次，前提可推出 False）。E3-33、E3-22、W17、W06/W08 RVV、W09 x86、W07 最终包均不受影响。负对照：E3-33 的错误 Ensure 和错误 lane 合同都让原证明失败，E3-22 的三个错误规格也都失败。受影响的只有 W13/W14/W15 的开发树，W14 的 `return_wit_1` 是空真的。**E3-33 解除"审计中"**；COMMON-RULES 新增 B1 条款，交包前必须做 scan_goal 扫描；已通知 W14 | 负对照通过 | `w18-qcp-byvalue-audit/work/REPORT.md`、`nc/` | — |
| 11-08 05:05 | **批准 W17：s8/u8 rminmax 全家 5 个 kernel**，NEON 原版 ≡ RVV `_tu` 修复版，VLEN 128/256/512；原版不等价作为主结果保留 | 复检 5/5 通过；B1 审计不受影响 | `w17-e3-rminmax-family/APPROVAL.json` | 撤回 APPROVAL |
| 11-08 05:08 | 新开 W24：E3-18 f32-vsqrt NEON↔AVX。consistent 路径的 sqrt 做证明；default 路径的 rsqrt 只做误差对照。补 W18 的空位 | 计划里的正/反对照对 | `w24-e3-vsqrt/BRIEF.md` | 停 scope |
| 11-08 06:20 | W23 完成 XNN-005 兄弟排查。登记候选 XNN-006（vlog）、XNN-007（x86/scalar 归约丢 NaN）、XNN-008（gemm/dwconv/vmulcaddc 的 sse/scalar minmax 把 NaN 变成上下界），并扩充 XNN-005。**更正 04:40 对 W19 的裁定依据**：测试器的 NaN 断言对 NaN 输入从不生效，XNNPACK 没有书面 NaN 契约，因此 NaN 怎么定性交用户（PENDING-USER P-NaN）。W19 的 MSG-02 已补充：先做 A ≡ B_fixed，"输入无 NaN"只作备选候选 | 原依据比估计的弱；定性会影响论文的 bug 计数和结论范围 | `research/bugs/xnnpack/XNN-005..008`、`PENDING-USER` P-NaN、`w19-e3-vexp/MSG-02.md` | 删除候选记录 |
| 11-08 06:25 | 新开 W25：E3-26 qs8-vadd-minmax NEON↔AVX2，整数、定点舍入，补 W23 的空位 | 选一个不涉及 NaN 的整数对 | `w25-e3-qs8vadd/BRIEF.md` | 停 scope |
| 11-08 06:40 | W14（E3-09 f32-rmax NEON↔RVV）交来条件包，worker 自跑 check.py rc=0。**不批准**：(1) NEON 单元靠 `kdup_float` 丢弃 B1 产生的重复资源，属于空真 VC（与 W18 审计一致）；(2) R35/R36 是手工补丁；(3) NaN 条件等用户裁定（P-NaN）。等 v1.12/v1.13 发布后重新生成。裁定写在 `w14-e3-f32rmax/MSG-03.md` | 空真 VC 不算证据；正式包只认工具输出 | `w14-e3-f32rmax/MSG-03.md` | — |
| 11-08 06:42 | 新开 W26：E3-35 x32-transposec NEON↔SSE（纯数据搬运，预期相等），补 W14 的空位 | 选一个干净的正例 | `w26-e3-transposec/BRIEF.md` | 停 scope |
| 11-08 07:05 | W05 交来 v1.12（NEON X-C，默认关闭，用 `config-neon-xc.json` 打开；sha256 `cea46c1c…145a`）。W13 的 repro 改写后，VC 左端不再有重复的 `output_pre |->_`，W15 的 vcopysign NEON 单元 QCP 123 s 通过。W13 vtanh 单元的 QCP 两次都在 7200 s 超时，裁定由 W13 用真实合同重跑，整核 QCP 上限放宽到 14400 s。监督者开始独立复检；同时恢复 W05 做 v1.12.1（G-R24w、R35、R36） | 先解锁 W14、W21，HVX X-C 留到 v1.13 | `rechecks/w05-v112/`、`w05-tool-v15/MSG-10.md`、`w05-tool-v15/work/repro/evidence-vc.txt` | 停 W05 run10 |
| 11-08 07:10 | W26（E3-35 transposec NEON↔SSE）第 1 轮：差分约 5.6 万例，没有反例；卡在 G-T4（`_MM_TRANSPOSE4_PS` 展开成 do-while(0)）和 NEON X-C 上。G-T4 批准为通用规则 R38（do{S}while(0) 去壳，S 里有属于这层循环的 break/continue 时拒绝），放进 v1.13。NEON 尾部 `val[3]` 未初始化：建模为任意值，并在报告里记为观察（可能读取不确定值），不算 bug | 去壳不改变语义；整宏合同会增加信任基础 | `w26-e3-transposec/MSG-02.md`、v112-queue 第 10 条 | 从队列删除 |
| 11-08 07:15 | W08（E2 f32-ibilinear SSE→RVV）交包：worker 自跑 rc=0，10 道门禁全部通过，条件 C-008（用户确认）、C-013、C-014，工具 v1.10 已放进包内。监督者开始从空目录独立复检 | 复检是批准的前提 | `rechecks/w08-final/` | — |
| 11-08 07:20 | W22（E3-23）第 1 轮：RVV 整核在三种 VLEN 下已证，B1 扫描 0 个重复地址，包 rc=3 等 NEON X-C；原版只在 NaN 输入上不等价。C-1（zp 在 int8 范围内，依据 check_zero_point）采用为 L1 条件；C-2（无 NaN）并入 P-NaN | 算子层拒绝越界零点 | `w22-e3-f32qs8cvt/MSG-02.md` | — |
| 11-08 07:30 | **规则工具 v1.12 批准并合入仓库**（`rvv_ptr_lower.py` `cea46c1c…145a`，新增 `config-neon-xc.json`）。复检：规则夹具 285/285；默认配置下的回归与 v1.11 逐字节相同；x86 五核不变。用 X-C 配置处理未预处理的原始 NEON 回归集时 40/40 被拒，与说明一致，NEON X-C 需要 `--preprocessed` 的 shim 单元。B1 的证据是 repro 改写前后的 VC 对比，以及 W15 单元 QCP 通过。COMMON-RULES 新增 NEON 生成方式条款 | 复检通过 | `rechecks/w05-v112/`；备份 `repo-v111-backup/` | 用备份恢复 |
| 11-08 07:32 | v1.12 合入后，恢复 W22、W13、W15 三个被 NEON 阻塞的 worker（消息 `NEON-XC-READY.md` 加各自的补充），回到 12 个并行。W19、W26 和 W14/W21（等 v1.12.1）稍后补位 | 优先恢复最可能交包的 W22 | `w*/MSG-03.md` | 停 scope |
| 11-08 07:50 | W16（E3-25 qs8-f32-vcvt NEON↔AVX2）交包：worker 自跑 rc=0，911 条义务只用白名单公理。条件审查：C-007（zp 为 int8，已采用）；`batch+7` 可读字节（XNN_OOB_READS / XNN_EXTRA_BYTES，与 C-011/C-015 同一依据）；batch ≤ 2^61−1（对象大小上界）。三条都有依据，可以接受。监督者开始独立复检；W26 恢复做 NEON 一侧，补 W16 的空位 | 复检是批准的前提 | `rechecks/w16-final/`、`w26-e3-transposec/MSG-03.md` | — |
| 11-08 07:50 | W25 的 scope 内存涨到 232 GiB：同一个 AvxBlocks.v 有 5 代 coqc 并存，最大的占 132 GB，超过 32 GiB 的上限。杀掉较早的 4 个和一个对 / 的全盘 bfs，留下最新的一个，并留了通知 | 超限，而且旧几代编译已经没用 | `w25-e3-qs8vadd/work/SUPERVISOR-NOTICE-mem.md` | — |
| 11-08 08:30 | W05 交来 v1.12.1（G-R24w、R35、R36；sha256 `930b533a…0d19`）：W21 的 AVX 原版和 W14 的 RVV/NEON 原版都是 0 拒绝，规则夹具 301/301，变异 89/89。三个决策项都接受。监督者开始独立复检；W05 恢复做 v1.13（R31 x86 常量宏、G1、G5、R38、R34，余力做 HVX X-C） | 解锁 W14、W21，并为 W13、W19、W26 的 x86 一侧铺路 | `rechecks/w05-v1121/`、`w05-tool-v15/MSG-11.md` | 停 W05 run11 |
| 11-08 08:40 | **批准 W16：E3-25 qs8-f32-vcvt NEON ≡ AVX2（两个原版，有条件：C-007、XNN_EXTRA_BYTES 多读、对象大小上界）**。原版在 zp 越界时不等价，作为主结果保留。复检从空目录跑，rc=0，11 道门禁全部通过；B1 扫描 0 个重复地址。不依赖 P-NaN | 复检和规格审查都通过 | `w16-e3-qs8f32cvt/APPROVAL.json`、`rechecks/w16-final/` | 撤回 APPROVAL |
| 11-08 08:45 | **批准 W08：E2 f32-ibilinear SSE→RVV（有条件：C-008、C-013、C-014）**。复检从空目录跑，rc=0，10 道门禁全部通过；B1 扫描 2356 个 VC，0 个重复地址。HVX 目标未做 | 复检和规格审查都通过 | `w08-e2-f32ibilinear/APPROVAL.json`、`rechecks/w08-final/` | 撤回 APPROVAL |
| 11-08 08:55 | **规则工具 v1.12.1 批准并合入**（`930b533a…0d19`）。复检：规则夹具 301/301；与 v1.12 相比只有预期的 2 个 kernel 变化（多了 `!= 0`）；x86 不变；W21 的 AVX 原版 rc=0。W14、W21 的恢复消息已经准备好，进入 `QUEUE.md` 排队，有空位就恢复，保持 12 个并行 | 复检通过；遵守 12 个并行 | `rechecks/w05-v1121/`、`QUEUE.md` | 用备份恢复 |
| 11-08 09:45 | W25（E3-26）第 1 轮：lane 层模型等价已证，可达参数集差分约 3.29e11 例，0 不一致；x86 一侧卡在 R29 的嵌套宏型 intrinsic 上，R29m 批准排进 v1.13。输入输出不相交涉及原地执行，交用户决定（P-alias）。W25 进队列；从队列恢复 W14（用 v1.12.1 重新生成） | 维持 12 个并行 | `w25-e3-qs8vadd/MSG-02.md`、PENDING-USER P-alias | — |
| 11-08 10:30 | W15（vcopysign）的 NEON 一半门禁全部通过（B1 扫描 243 个 VC，0 个重复），AVX/HVX 等 v1.13。批准 G6 为 R39（浮点字面量 `D.f` → `D.0f`，绕开 QCP 把 `-0.f` 当成 +0.0 的缺陷）；登记 C-016（+31 个 float 的多读，依据 Hexagon 的 XNN_EXTRA_BYTES = 128）。从队列恢复 W21（用 v1.12.1） | 维持 12 个并行 | `w15-e3-vcopysign/MSG-04.md`、CONDITIONS C-016、队列第 12 条 | — |
| 11-08 10:40 | W24（E3-18 vsqrt NEON ≡ AVX consistent sqrt）交包：worker 自跑 rc=0，11 道门禁全部通过，B1 扫描 0 个重复；条件 C1 = 多读 batch/4+3 个 float（与 C-015 同一依据）。监督者开始独立复检。从队列恢复 W19，先做 NEON 一侧，x86 一侧等 v1.13 | 维持 12 个并行 | `rechecks/w24-final/`、`w19-e3-vexp/MSG-03.md` | — |
| 11-08 10:50 | W24 复检第 1 次 rc=1：ledger 的 contracts 树哈希把 3 个 Coq 的 `.aux` 构建产物也算了进去，而我复检时清掉了编译产物（这属于打包缺陷，不是证明问题）。把这 3 个 .aux 复制回来后重跑；批准时会要求 W24 把构建产物排除出树哈希 | 复检要从干净的副本出发 | `rechecks/w24-final/check-try1.log` | — |
| 11-08 10:50 | **批准 W24：E3-18 vsqrt，NEON 原版 ≡ AVX consistent 路径原版（条件是多读 batch/4+3 个 float）**。第 2 次复检 rc=0，11 道门禁全部通过；B1 扫描 2292 个 VC，0 个重复。打包缺陷（树哈希包含 .aux）列为后续修复项 | 复检通过 | `w24-e3-vsqrt/APPROVAL.json` | 撤回 APPROVAL |
| 11-08 11:05 | W26 第 2 轮：与工具无关的 Coq 数学核心已证完（无 Admitted），真实单元要等 R38（SSE 一侧）和元组标量化（NEON 一侧，批准为 R40，与 R39 重号故改号）。do-while 段错误先用 X-C 形式试；仍然崩溃就走人工补丁流程，需用户签字。W26 进队列，从队列恢复 W25 先做 NEON 一侧 | 维持 12 个并行 | `w26-e3-transposec/MSG-04.md`、队列第 13 条 | — |
| 11-08 11:30 | W09（E2 velu）x86 一侧卡在"函数内 float 常量表"上，批准为 R41 排进 v1.13；RVV 和桥接 564 个义务都通过。新 Axiom `addr_of_arrow_field` 交用户（P-axiom，建议批准）。W09 进队列 | 新 Axiom 必须由用户决定 | `w09-e2-f32velu/MSG-03.md`、PENDING-USER P-axiom | — |
| 11-08 11:35 | 新开 W27：E3-38 f32-vcmul NEON↔FMA3，验证融合乘加位置不同能否造成差异，补 W09 的空位（队列里的 worker 都在等 v1.13） | 维持 12 个并行 | `w27-e3-vcmul/BRIEF.md` | 停 scope |
| 11-08 12:25 | W14（E3-09 f32-rmax NEON↔RVV）第 3 轮：NEON 一侧用 v1.12.1 X-C 重新生成，不再用补丁和 kdup；worker 自跑 rc=0，B1 扫描 374 个 VC，0 个重复。监督者开始独立复检；无 NaN 条件仍等 P-NaN，所以只能是条件性批准。新开 W28（E3-37 vhswish NEON↔RVV）补位 | 维持 12 个并行 | `rechecks/w14-final/`、`w28-e3-vhswish/BRIEF.md` | — |
| 11-09 02:10 | 额度在 11-08 约 12:19–14:40Z 打断了 11 个 worker（W05/06/07/12/13/19/20/22/25/27/28），W21 run02 一开始就异常退出。W14 复检第 1 次失败：包里 tools-vendor 的相对符号链接依赖目录深度，属于打包缺陷；把副本移到相同深度后重跑。已重写恢复队列 `QUEUE.md`，等用户确认后再恢复 | 用户要求先整理和汇报 | `QUEUE.md`、`RESUME-LIMIT2.md` | — |
| 11-09 02:20 | 用户："恢复 12 个"。按 QUEUE.md 的 A 段恢复 W05/07/22/13/06/12/19/25/20/27/28 和 W21（共 12 个），消息为 `RESUME-LIMIT2.md`；W21 另附 MSG-02。B 段（W09/W15/W26）等 v1.13 | 用户确认 | `QUEUE.md` | 停 scope |
| 11-09 02:40 | 用户决定：P-NaN 采纳建议（算一类错误，有简单修复的就修复）→ 新增 C-017，XNN-005..008 合并为一类；P-axiom 批准 → 加进 STANDARD 白名单。查明：XNNPACK 有意不加 restrict（测试器显式测原地执行），QCP 解析 restrict 但不建模。ledger.py 修正：进程已死但没有退出码的 run，墙钟算到最后一个事件（此前 W04/W09/W10 被一直累计到当前时间） | 用户决定；ledger 有偏差 | CONDITIONS C-017、STANDARD 白名单、`ledger.py.bak-20261109` | 撤回 |
| 11-09 03:00 | 用户决定 P-alias：原地调用列为限制，暂不额外证明 → 登记 C-018。适用于所有测过原地调用的逐元素 kernel，**包括已批准的 E2 vsigmoid、E3-18 vsqrt、E3-22 vlrelu**，三者的 APPROVAL 已补注。正在做相关 kernel 的 11 个 worker 已收到通知 | 用户决定 | CONDITIONS C-018、`NOTICE-C018.md` | 撤回 |
| 11-09 03:20 | **监督者分派错误**：W20（11-08 02:45 新开）与 W12 都是 E3-34 s8/u8-vclamp，重复了约 11 worker-小时。W20 已停，阶段 1 成果（差分、XNN-001 反例）只读交给 W12 复用；E3-34 由 W12 负责到底。新开 W29：E3-08 f32-vclamp NEON↔AVX（这才是原本想派给 W12 的题），维持 12 个并行 | 避免继续重复 | `w12-e3-vclamp/work/SUPERVISOR-NOTICE-w20-overlap.md`、`w29-e3-f32vclamp/BRIEF.md` | — |
| 11-09 02:55 | W05 交来 v1.13：工具编号 R39（do-while 去壳）、R40（XNN_SIMD_CONST 宏）、R41（宏型 intrinsic 回折）、R42（多声明符拆分）、R34、G1、G5。W19/W13/W26-SSE/W15 的原版都是 0 拒绝；规则夹具 341/341，变异 126/126。R42 和 R41 的表驱动方式批准，编号以工具为准。我实测发现队列后加的 4 条没有做，W25 的 AVX2 仍被拒，W09 仍会遇到 QCP 局部数组问题，因此重新编号为 R43–R46，放进 v1.14 让 W05 继续做。监督者开始独立复检 v1.13 | 解锁工作的关键路径 | `rechecks/w05-v113/`、`w05-tool-v15/MSG-12.md` | 停 W05 |
| 11-09 03:00 | **批准 W14：E3-09 f32-rmax NEON≡RVV（C-017 无 NaN 条件，按用户 P-NaN 决定）**。原版只在 NaN 上不等价，作为主结果保留。复检 rc=0，12 道门禁全部通过；B1 扫描 748 个 VC，0 个重复。打包缺陷：tools-vendor 的符号链接依赖目录深度 | 复检通过，用户已决定 P-NaN | `w14-e3-f32rmax/APPROVAL.json` | 撤回 |
| 11-09 04:15 | W12（E3-34 s8/u8-vclamp NEON↔AVX2）交包：worker 自跑 rc=0，826 个 VC，B1 扫描 0 个重复。lo≤hi 采用为 L1 条件 C-019（init 函数里有 assert）；新 Axiom Hsz（sizeof __m256i = 32）交用户（P-axiom2）；NEON 没用 neon-xc，但扫描干净，作为例外接受。监督者开始独立复检 | 用户决定新公理 | `w12-e3-vclamp/MSG-03.md`、`rechecks/w12-final/` | — |
| 11-09 04:20 | **规则工具 v1.13 批准并合入**（`6c617159…8d13`）。复检：规则夹具 341/341；RVV/NEON 回归（默认和 neon-xc 两种配置）与 v1.12.1 逐字节相同，x86 六核相同 | 复检通过 | `rechecks/w05-v113/` | 用备份恢复 |
| 11-09 04:35 | W12 复检通过：rc=0，11 道门禁全部通过，134 个模块，B1 扫描 1574 个 VC，0 个重复。只等用户对 Hsz 的决定（P-axiom2）就能批准 | — | `rechecks/w12-final/` | — |
| 11-09 05:00 | 应用户要求机器验证 Hsz：写了 `Consistency.v`，先验证抽象出的陈述与 QCP 原公理逐字相同（用原公理证出），再给出具体模型，证明白名单里的 QCP 公理加 Hsz 同时成立，编译通过。附带发现并证明 QCP-B2：未列入白名单的 `addr_of_arrow_field_inv` 能推出 False；检索确认没有任何包用到它，已在白名单和 COMMON-RULES 里标为禁用 | 用户要求证明 | `rechecks/axiom-consistency/`、`research/bugs/qcp/QCP-B2-…` | — |
| 11-09 05:10 | 用户批准 Hsz（P-axiom2），已加入 STANDARD 白名单。**批准 W12：E3-34 s8/u8-vclamp NEON≡AVX2（C-019，原版 lo>hi 时的不等价 XNN-001 作为主结果）** | 用户决定 + 复检通过 | `w12-e3-vclamp/APPROVAL.json` | 撤回 |
| 11-09 05:25 | 公理覆盖核查：把全部包 allowlist 的并集（18 项）与模型逐项比对。QCP 公理 7 项和 Hsz 都被 Consistency.v 的模型覆盖，32 位实例 TestNotations.addr_of_arrow_field 由 Coverage.v 补上。Coq 标准库的 5 条公理不在机器证明范围内，依据是 Coq 官方公认的一致性 | 用户问是否全部检查过 | `rechecks/axiom-consistency/Coverage.v` | — |
| 11-09 05:05 | 用户要求管理五小时额度：当前已用 77%，07:00Z（太平洋时间 23:00）重置。保留最接近出结果的 4 个 worker（W05 v1.14、W07 qs8-vprelu 只剩 AVX2、W22 f32-qs8-vcvt、W13 vtanh），其余 8 个只对 claude 进程发 SIGSTOP 暂停，正在跑的 coqc/qcp 作业继续算完，不损失进度。07:01Z 自动 SIGCONT 恢复 | 用户指示 | `PAUSED-PIDS.txt`、`thaw-at-0701.sh` | 立即 kill -CONT |
| 11-09 05:55 | 应用户要求做了 reward-hack 和绑定审计（3 个只读 agent，监督者抽查）。全部包都没有发现作弊迹象。E3-22 降为未定稿（私有工具），HVX 探针维持探针定位（草稿工具）；W10/W12/W04/W14/W16/W17/W08 记下后续修补项。COMMON-RULES 补充门禁最低要求六条 | 用户要求 | `research/project-plan-20261102/AUDIT-20261109.zh-CN.md` | — |
| 11-09 06:05 | 用户：安排修补，但要考虑额度，等 11 点（07:00Z）之后。已写好 8 份修补消息（`w*/MSG-FIX.md`）和顺序队列 `QUEUE-FIX.md`；07:00Z 以后有空位就按顺序启动，并行不超过 12 个 | 用户指示 | `QUEUE-FIX.md` | — |
| 11-09 06:10 | 修补优先于新开 E3：停掉 W28（vhswish）和 W29（f32-vclamp），它们几乎没开始，会话 ID 已记入 QUEUE.md 的 E 段。空出的两个名额在 07:02Z 自动启动修补：W02 的 E3-22 重新生成，以及 W10 的门禁收紧。07:01Z 解冻其余 6 个 | 把额度先用在纠正已批准结果上 | `fix-at-0702.sh` | — |
| 11-09 06:10 | 冻结中的 W15 以 129（SIGHUP）退出，原因不明，可能是挂起太久后连接被断开。已从解冻列表里移除；07:02Z 和修补任务一起，用 RESUME-LIMIT2 恢复它 | — | `fix-at-0702.sh` | — |
| 11-09 07:05 | W21（E3-10 f32-rmax NEON↔AVX，C-017）交包：worker 自跑 rc=0，B1 扫描 372 个 VC，0 个重复。监督者开始复检。反例只在模型层面，加进修补队列。W12 修补从队列启动 | — | `rechecks/w21-final/` | — |
| 11-09 07:50 | **批准 W21：E3-10 f32-rmax NEON≡AVX（C-017）**。复检 rc=0，12 道门禁全部通过。后续修补：反例要落到 C 级（已在修补队列中） | 复检通过 | `w21-e3-f32rmax-avx/APPROVAL.json` | 撤回 |
| 11-09 08:15 | W05 交来 v1.14（R43 浮点字面量、R44 NEON tuple、R45 局部 float 表、R46 嵌套宏型 intrinsic），四项验收都达成，规则夹具 388 个、变异 34 个。监督者开始复检。W05 暂不安排 v1.15（HVX X-C 等 E2 的 HVX 方向定了再做），空出的位置从修补队列启动 W14 | 额度和方向 | `rechecks/w05-v114/` | — |

## 2026-11-09 09:55Z 规则工具 v1.14 合入；恢复 W09/W26/W04
- v1.14（R43–R46）复检通过：夹具 388/388；相对 v1.13，RVV/NEON/X-C 回归只差版本号，x86 只有 R45 对 velu 的预期差异。已合入 `tools/rvv_ptr_lower`，v1.13 备份在 `rechecks/repo-v113-backup/`。通知 `TOOLS-114-READY.md`。
- 名额（并行 12）：W09（E2 velu，等 R45）、W26（E3 transposec，等 R44）、W04（修补队列下一个）。理由：W09 属于 E2，优先级高于剩余修补；W26 被工具卡了一天多。
- W12、W14 修补已交付（各自报告 rc=0），待复检。

## 2026-11-09 10:05Z W27 / E3-38 f32-vcmul：等价被反驳（非 bug）
- 结果：NEON u8 与 FMA3 u16 在 n≥16 时不等价，有限输入下相差约 1 ulp（FMA3 的 u16 块融合了第二个乘积）；溢出时 NEON 得 NaN（`-Inf - -Inf`），FMA3 得 `-Inf`。两侧各自证明等于具名 Coq 函数，反例在 `Cex.v` 中由已证合同推出；`0≤n<16` 时等价（`Equiv.v`）。
- 裁定：记为 L1 "合法数值策略差异"，不计为 XNNPACK bug（XNNPACK tester 只要求相对误差 ≤1e-4）；与 NaN 无关，C-017 不适用。**不做** B_fixed（去融合）变体：那是改数值策略，不是"简单修复"。
- 条件 C1（输入可多读到 2n+3 个 float）：依据 `XNN_OOB_READS` / `XNN_EXTRA_BYTES`，与 C-016 同类，监督者按"有 XNNPACK 合同依据"处理，等复检后登记进 CONDITIONS。
- 待办：监督者从空目录复检（排在 W12/W14 复检之后）；预期 rc=3（门禁全过，`equivalent` 登记在 missing_items）。

## 2026-11-09 10:25Z W15 / E3-36 f32-vcopysign：NEON、AVX、HVX 三方逐比特等价（f4 rc=3），恢复 W15 收尾
- 三个整核在 `equivalent` 下逐比特等价。rc=3 是因为 pending 里有三项：
  - G6（check.py 里用 sed 处理 `-0.f`）：v1.14 的 R43 已覆盖，要求 W15 改用仓库工具并删掉 sed。
  - HVX 的五个非平凡 wrapper 作为无函数体合同使用：按门禁最低要求第 6 条接受，因为 qemu-hexagon 差分测试执行了原函数体。要求补一道门禁，确认差分测试调用的是原函数、没有重新定义；REPORT 里要写明，这五个 wrapper 的忠实性来自测试，不是证明，属于可信基。
  - C-016：已登记，把标记改正。
- W15 更正了之前对 G6 的描述：QCP 没有丢掉 `-0.f` 的符号，问题是输出了 Coq 不接受的 `0.` token。我要求 W15 确认 R43 能解决这个问题。
- 这是第一对证明 HVX 参与等价的结果。复检通过之前不算 E3 的正式结果。

## 2026-11-09 10:35Z 夜间额度管理（用户：温和处理，避免被强制截断）
- 10:31Z：5 小时窗口已用 66%，12:00Z 重置；周额度已用 26%。按 07:00Z 以来的速率推算，到重置时约 92–95%，余量很小。
- 做法：
  - 每约 25 分钟查一次额度。
  - 预计会超过约 92% 时，先停仍在频繁调用模型、离出结果还远的 worker。正在等长任务（qcp/coqc）的 worker 几乎不耗 token，先保留。
  - 停的方式：用 `pause-gentle.sh` 停掉 scope，会话 id 记在 `PAUSED-LIMIT3.txt`。
  - 窗口重置后用 `resume-limit3.sh` 和 `RESUME-LIMIT3.md` 恢复。
  - 额度紧张时不启动新的修补，并给监督者自己留出余量。
- 优先级：
  - 先保：E2（W06、W07、W09、W10）、快要收尾的 W15，以及修补中的 W04、W16。
  - 先停：W13、W19（性能调优耗时长）、W25、W26、W22。
- 10:40Z：用户要求少做检查以节省 token。取消 25 分钟一次的检查；现在就先停 W13、W19（性能调优、调用模型多），12:05Z 自动恢复；其余 worker 照常跑。
- 10:55Z：W04 修补交付（原版反例进门禁：QEMU 上 A 与原版 B 在 VLEN 128/256/512 下分别有 1155/928/575 例不同；v1.14 已钉住）。空出的名额暂不补，W17 推迟到 12:05Z 启动，以节省额度。
- 11:05Z：W10 修补交付（rc=0，327 PASS），待复检。W08 修补推迟到 12:05Z。
- 11:30Z：W22 / E3 f32-qs8-vcvt（NEON↔RVV）交付，check.py 结果 rc=0。
  - 原版不等价，有两个反例：
    - CEX-1：输入 NaN，NEON 得 0，RVV 得 −128。归入 NaN 类（XNN-005 族），不单独计数。交换钳位顺序也修不好，因此不做变体。
    - CEX-2：zp=32641，超出 XNNPACK `check_zero_point` 允许的范围，所以不是 bug。
  - 在 C-1（zp ∈ [−128,127]，有 XNNPACK 依据，11-08 已采纳）和 C-017 两个条件下证明等价。
  - 已排入复检。W21 修补推迟到 12:05Z 启动。
- 11:35Z：W12、W14 的 v3 修补包复检通过：监督者从空目录运行 rc=0，门禁全部为 true，B1 扫描 0 重复，没有出现禁用公理。APPROVAL 已更新，证据换成 pkg-v3。
- 11:56Z：W15 / E3-36（NEON、AVX、HVX 三方逐比特等价）收尾完成，worker 自己的运行 rc=0：用 v1.14、删掉 sed、加了 HVX wrapper 门禁、C-016 已标注。复检排在 batch3，复检时我会对 wrapper 门禁做一次反例变异，W15 自己没做。
- 12:05Z：额度窗口已重置。按计划自动恢复 W13、W19，并启动 W17、W08、W21 的修补。修补队列已全部派完，现在并行 11 个。空着的 1 个名额不补：W28、W29 仍然暂停，等用户决定是否继续扩展 E3。
- 12:10Z：
  - **W02 / E3-22 v3 复检通过**（rc=0），APPROVAL 待我审完它列出的候选条件后更新。
  - **W15 复检失败**：`hvx/deps.json` 里写着包所在的路径，包搬到别处就对不上了。这是打包问题，sha256 全部一致。已发 MSG-07，要求改用相对路径并做一次换目录测试。
  - **W21 的修补消息漏发**：我把补充内容追加到了一个原本不存在的 MSG-FIX.md，结果 W21 只收到工具通知。这是监督者的失误。已补发 MSG-FIX2，内容是原版反例进门禁、落到 C/QEMU 级，以及把 diff_kernels 放进包里。现在并行 12 个。
- 12:07Z：W02 / E3-22 由临时批准转为正式批准，附带条件 C-018 和 C-020。C-020 已登记：输入可多读 3 个 float，依据是 XNN_OOB_READS 和 XNN_EXTRA_BYTES，与 C-016 同类。
- 12:10Z：**W09 / E2 f32-velu 交付**：AVX2 和 RVV（VLEN 128/256/512）逐位相等，或同为 NaN。worker 自己的运行 rc=0，18 个门禁全过。前提是 C-009 和 C-018；原版在 beta∈{0,±Inf,NaN} 时不等价，这个反例已在原版源上的 C/QEMU 级复现。已开始复检（batch4）。三项裁定：
  1. 合同库里 `__m256i_u` 写成 `__m256i`：两者是同一个向量类型，只差对齐属性。QCP 不建模对齐，这个改动不影响任何值或内存断言，所以以监督者级别接受，并记一条工具待办：让原型与调用处对齐。
  2. 证明层生成器（只加 QCP 注释、不改 C token）：允许，前提是门禁核对去掉注释后的 token 与工具输出完全相同。复检时我会核对这一点。
  3. C-009 维持原样，不并入 C-017。原因是 beta=0 和 ±Inf 不是 NaN 输入，不属于 NaN 类。
  - 12:20Z 核对 ruling 2：`gen_units_x86.py` 只在 tool 输出上加注释（不变式、where、合同）和一个固定的前端头：`restrict` 置空，`assert` 改成 `qcp_assert`，`XNN_UNLIKELY` 视为恒等，另外有 typedef 和参数结构体。kernel 的 C token 不变。门禁没有显式做 token 比对，但生成器会断言恰好 2 个循环，还会断言文件作用域里除了 R45 的表没有别的文本。以监督者级别接受；记一条待办：让 W09 下一轮加上去掉注释后的 token 比对门禁。
- 12:40Z：W04 v3 复检通过（rc=0）。W10 v3 复检在 G1 失败：ledger 引用了包外的 `../target-gen`，第二次出现，属于打包问题。已发 MSG-FIX2 要求包自包含，并做一次换目录测试；同时我把 target-gen 放在包旁边单独复检，确认证明本身。W15 正在跑换目录测试。
- 12:45Z：W15 改好了 deps 路径，换目录测试 rc=0；我已开始换位置复检（batch6）。我对 HVX wrapper 门禁做了变异测试：宏重定义、函数重定义（含跨行写法和带属性宏的写法）都会被拒；#undef 和函数指针/别名宏不会被拒，但它们改不了实际执行的函数体，而且依赖文件检查已保证定义只出现在钉住的 f32-hvx.h 里，所以接受。
- 12:45Z：W16 v3 交付。我接受它把所有 NaN 乘积（包括 0×Inf）的合同放宽成关系式：这样更忠实，spec 不变。它没做最低要求第 3 条（反例进门禁）和第 4 条（--update 开关），原因是我的修补消息里没写，是我的疏漏。已发 MSG-FIX2 补这两条，并要求做换目录测试。
- 12:55Z：W17 v3 交付（五个包均 rc=0）。它的 NEON 单元没有改用 X-C 方式；因为 B1 扫描 0 命中、包里也没有按值结构体的堆写出参，我接受。已排复检（batch7）。另外，W10 的旁置复检失败，是我传了相对 run-dir，属于监督者操作失误，已改用绝对路径重跑。
- 13:07Z：W25 的 scope 内存到 235G，接近 256G 上限。原因是 32 个 coqc 并行（同一批启动，每个 8–20G），不是孤儿进程。主机还有约 680G 可用，我把这个 scope 临时提到 384G（仅运行期），避免 coqc 被 OOM 杀掉。用户的 32×16G 预算政策允许这样做。
- 13:08Z：**W15 / E3-36 f32-vcopysign 正式批准**，条件是 C-016 和 C-018。NEON、AVX、HVX 三方的原版 kernel 逐比特等价，这是第一个有 HVX 参与的等价结果。监督者在换位置的副本上从空目录复检：rc=0，pending 为空，B1 扫描 1736 个 VC、0 重复。可信基注记：HVX 的五个 wrapper 的忠实性来自测试，不是证明。
- 13:22Z：W21 v3 交付（rc=0，13 个门禁）：原版反例已进门禁，落到 C/QEMU 级，期望值文件也进了包。已在同一路径深度的位置排复检（batch8）。包里的 tools-vendor/root 用相对链接指向仓库根，这些链接依赖路径深度；作为已知打包限制记录，不阻挡批准。
- 13:40Z：**W27 / E3-38 复检 rc=3，门禁全部为 true，按"被反驳"结果批准**。登记 C-021：输入可多读 3 个 float，依据 XNN_OOB_READS。
- 13:40Z：**W07 / E2 qs8-vprelu（AVX2↔RVV）证明完成**，没有反例。它的 check.py 还不满足门禁最低要求：没有合同逐字相等检查、没有 `--run-dir`、`--only` 部分运行也能得到 rc=0、没有记录命令行、工具没钉 sha256。已发 MSG-07，把六条逐条列出，避免重犯 W16 那次的疏漏。暂不复检，等它修完。
- 14:25Z：**W09 / E2 f32-velu 复检通过，正式批准**（条件 C-009、C-018）。复检结果：rc=0，18 个门禁全部为 true，B1 扫描 1255 个 VC、0 重复。**E2 到 3/5。**
- 14:25Z：**W21 / E3-10 v3 复检通过，APPROVAL 已更新**。复检结果：rc=0，13 个门禁全部为 true，其中包括 C 级反例门禁。
- 14:30Z：**W22 / E3 f32-qs8-vcvt 复检，证明部分通过**（351 PASS）。门禁还缺合同逐字相等检查和 status.json 的命令行记录，部分运行也没有挡住，已发 MSG-05 去补。证明结果先记为"复检通过、门禁待补齐"，补完后正式批准。
- 14:30Z：**W16 v3 交付**：原版反例已进门禁，在 C/QEMU 级复现；开关不可能产生 passed=true，我已读代码核对。已开始复检。第一次复检是我放错了路径深度（包内的 tools-vendor/root 用相对链接），这是我的操作失误，已停掉，在正确深度重新开始。
- 15:55Z：复检结果：
  - **W16 v3 和 W17 v3（五个包）通过，APPROVAL 已更新。** W16 B1 1984 个 VC、W17 B1 3952 个 VC，都是 0 重复。
  - **W10 证明本身复检通过**（rc=0，target-gen 放在包旁边），打包修补还在等 W10 交付。
  - **W22 v3 交付**：合同逐字相等检查（含变异测试）、status.json、partial 运行和工具钉 sha256 都补齐了，worker 自己的换目录测试通过。已开始复检（batch10）。
- 16:10Z：W08 v3 交付了已点名的项（工具 v1.14 钉住、去掉 --update、记录命令行，B1 扫描 1178 个 VC、0 重复）。合同逐字相等这一条，因为我的修补消息与六条最低要求说法矛盾而漏掉了，已发 MSG-FIX2 补齐，同时要求做不同深度的换目录测试。
- 16:15Z：W07 v3 已补齐六条（合同逐字相等，run-dir，--only 不算通过，工具钉 sha256，wrapper_exec 差分，第 3 条写明不适用）。但它自己的完整运行超过 2 小时后台时限，随 worker 结束被杀。bridge.c 的改动我已审过：params 加了 restrict，batch 上限改用 INT64_MAX（同一个常数），spec.c 没变，可以接受。不再让 W07 重跑，由监督者直接从空目录跑完整复检（batch11，时限 8 小时）。
- 17:08Z：**W22 / E3 f32-qs8-vcvt v3 复检通过，正式批准**，条件是 C-1、C-017、C-018。复检结果：373 个门禁全部通过，B1 扫描 0 重复。W26 的 scope 内存到了 232G，是 30 个 coqc 并行在跑；临时把上限提到 320G，主机仍有约 400G 可用。
- 17:30Z：W13 / E3 vtanh 的证明全部写完，但完整运行要 4–4.5 小时，超过 worker 单次调用 2 小时的上限，所以没拿到 rc=0。原版反例（NEON 越界读，SIGSEGV）已在执行级复现，并加进 check.py。fsep_apply 和 vc_auto_x 只是 tactic，Coq 会检查结果，不进可信基。由监督者直接在 rechecks/w13x 从空目录跑完整检查（batch12，时限 8 小时）。风险是 B 侧 c082 的单个引理耗时还没测过。
- 17:40Z：**W06 / E2 x8-lut**：RVV（三个 VLEN）、AVX2、HVX 都证明完成，B1 扫描 0 重复，没有使用新公理。预审两项（vtail 的 aligned(128)、Strategy opaque）我都接受。它的 check.py 还缺 difftest 重跑、命令行记录和 update 开关的处理，合同相等目前是按构造保证的，需要补一个显式门禁。已发 MSG-05，并说明超过 2 小时的完整运行由监督者来跑。
- 18:35Z：W26 交付中期结果。三项裁定：R47 批准为工具规则，派 W05 实现 v1.15，同时把'不确定值按任意值建模'作为建模假设报给用户；`bh = bh;` 补丁走人工改写流程，等用户签字（PENDING-USER P-W26）；C-022（tile ≥ 1）登记。恢复 W05 和 W26。
- 18:40Z：W26 的 `bh = bh;` 补丁预审通过，已在 PENDING-USER P-W26 中请用户签字；恢复 W26 继续 SSE 证明。
- 19:16Z：W06 v3 交付：28 个门禁全部通过，六条最低要求逐条满足（合同变异 12 例全部被拒；difftest 覆盖 AVX、RVV×3、HVX），换目录测试 rc=0。已开始复检（batch13）。
- 19:35Z：W05 交付 v1.15（R47）：夹具 406/406，22 个变异全部咬住，回归相对 v1.14 只多出 R47 的那一行。四项裁定：(1) 用到 R47 的包要在 ledger 里登记建模假设，同意；(2) 不做明确赋值分析，条件写入后再读的变量保持原样，同意；(3) x86 的 __m128i/__m256i/__m512i 继续拒绝，暂不定 lane 约定；(4) 浮点 lane 按比特 lane 建模，与 W14 的 FloatArray 合同对齐的事留给库维护，不阻挡。已开始复检（rechecks/w05-v115）。
- 20:15Z：W10 打包修好了（target-gen 入包，换目录测试 rc=0）。它自己追加的三处改动我都接受：qemu 段错误（rc 139 或 -11）时最多重试 3 次，输出不一致仍算失败；阶段并行，jobs 总数仍是 32；CPU 时间改为按子进程计，这只是它自设的预算，不是语义门禁。已开始复检（batch14），这次包旁边不放 target-gen。
- 20:31Z：**W06 / E2 x8-lut 复检通过，正式批准**：AVX2、RVV（三个 VLEN）、HVX 三方等价。E2 到 4/5，这也是第一个有 HVX 参与的 E2 结果。
- 20:31Z：**W06 / E2 x8-lut 复检通过，正式批准**：AVX2、RVV（三个 VLEN）、HVX 三方等价。E2 到 4/5，这也是第一个有 HVX 参与的 E2 结果。
- 20:40Z：**用户签字批准 W26 的 `bh = bh;` 补丁**（PENDING-USER P-W26 第 1 项）。补丁 sha256 记在 `w26-e3-transposec/work/SUPERVISOR-NOTICE-patch-signed.md`，补丁内容如有改动要重新签字。第 2 项（R47 建模假设）用户已知悉，没有否决。
- 21:10Z：**W07 / E2 qs8-vprelu 复检通过，正式批准**。完整运行由监督者执行：rc=0，B1 扫描 2201 个 VC、0 重复。**E2 达到 5/5**：vsigmoid、ibilinear、velu、x8-lut、qs8-vprelu。规则工具 **v1.15（R47）复检通过并合入**，v1.14 已备份；通知已放进 W26 目录。
- 21:12Z：W08 补齐了六条最低要求：合同逐字相等，18 个变异全部被拒；去掉了符号链接；换深度测试 rc=0。它新增的 qemu 信号重试（只对被信号杀死的运行重试，最多 3 次）与 W10 的做法一致，我接受。已开始复检（batch15）。
- 21:45Z：**用户批准整合 intrinsic 合同库。** 核对发现，"每个 ISA 一个共享合同库"这条规则实际没有执行：每个包各写一套，16 个已批准包共有 331 个被合同化的函数，其中 103 个跨包出现，78 个跨包写法不同；部分是语义差异，例如 NaN 写成确定性函数还是关系式。这是监督者的疏漏。新开三个 worker：W30 x86、W31 NEON、W32 RVV+HVX。共同要求见 `INTRINSICS-COMMON.zh-CN.md`。第一阶段交付盘点、不一致清单和设计说明后停下等审；第二阶段写规范库，做交叉核对引理（每个包的 Coq 函数要么证明等于规范函数，要么给出不一致的输入并到硬件上裁决），再用特殊值做差分测试。已批准的包一律不改；发现不忠实的合同时报给监督者处理。
- 23:15Z：**W13 / E3-01 f32-vtanh（NEON↔FMA3）正式批准**，条件是 C-018 和新登记的 C-023（多读 3 个 float）。完整检查约 4.5 小时，由监督者执行：rc=0，B1 扫描 2134 个 VC、0 重复。原版 NEON 的尾部越界读已在执行级复现。**W10 v3**（包已能自包含）和 **W08 v3**（合同逐字相等）复检通过，审计修补全部收口。
- 23:20Z：**W31（NEON 库）第一阶段交付**：11 个包含 NEON 合同，共 76 个不同的 intrinsic、159 个具名 Coq 函数。发现 3 处合同与硬件不符，都与 NaN 比特有关：W27 和 W22 的 `vmulq` 类合同，根源是 QCP 的 `fp32_mul` 对 NaN 结果一律给 `0x7F800001`；W02 的 `vmulq` 写成确定性函数，但 clang 会交换操作数。W31 初判这些都不影响已批准的结论，因为观察关系不区分 NaN，或者 spec 已经排除了这类输入；W22 还要再查。**另有一个前提问题：** W27 的 `vmlaq` 合同只在 `-ffp-contract=off` 下成立，而 XNNPACK 只对 GCC 加这个选项，clang 默认会把乘加融合成 FMLA。这样 E3-38 的"不等价"结论可能依赖编译选项，已让 W31 实测。8 项设计推荐全部采纳，并推广到三个 ISA（`INTRINSICS-RULINGS.zh-CN.md`），W31 进入第二阶段。
- 23:30Z：**W32（RVV/HVX 库）第一阶段交付**：10 个包，107 个函数名。不一致中最要紧的是 A1：W07、W08、W10、W22 的算术合同用的是 QCP 的 NaN（`0x7f800001`），而真实 RVV 给的是 `0x7fc00000`；各包的差分测试只比'两边都是 NaN'。W10 vsigmoid 有 reinterpret，NaN 的位模式可能传到后面，已要求在 QEMU 上实测。A2（HVX 非对齐 store）和 A3（vl=0）都不可达。D1–D8 已裁定（RULINGS 第 10–15 条）；vsetvl 采用 W14 的确定性参数化形式，并禁止把 vf 写成 Parameter。
- 23:50Z：**W30（x86 库）第一阶段交付**：5 个已批准包共 19 个合同在 NaN lane 上与真机不符；整数、洗牌、移位类 0 不一致。三个 worker 合起来，这已经是系统性问题：QCP FloatLib 的 NaN 比特不忠实，加上编译器会交换操作数，再加上各包差分测试只比较'都是 NaN'。处置交用户决定（PENDING-USER P-NaN-bits，推荐 (a)：保留批准，写明 NaN 比特抽象这一前提，补整核端到端 NaN 差分，发现问题的包再返工）。D1/D3/D4/D5 已裁定（RULINGS 第 16–20 条）。W30 进入第二阶段。
- 00:05Z（11-10）：**用户决定 P-NaN-bits：先记录，暂不处理，后续再处理。** 7 个受影响包的 APPROVAL 加了 known_issue_nan_bits 注记；整核端到端 NaN 差分暂停（RULINGS 更新已放进三个 worker 的目录）；三个 worker 继续第二阶段的库工作。
- 01:25Z：**W31 NEON 规范库第二阶段交付**：95 个 intrinsic 加 13 个拷贝辅助；145358 例逐比特差分 0 不一致；189 条交叉核对引理或反例；check.py rc=0。已开始复检（batch16）。两项专查的结果：
  1. W22 的 NEON 函数层没有 no_nan_prod 前提，但 NaN 乘积之后只接 `vcvtnq`（NaN 一律转成 0），已证明 `w22_chain_nan`，结论不受影响。
  2. **E3-38 vcmul 的形式化反例（Cex.v）和"n<16 时相等"都依赖 `-ffp-contract=off`。** clang 默认编译下这两个见证都不再成立，但"NEON 原版 ≠ FMA3 原版"仍然成立：n=1 时虚部差 1 ulp，已实测，尚未形式化。已记入 W27 的 APPROVAL；论文表述要写明编译前提。在 clang 默认下重新推一个形式化反例是可选的后续工作，暂不做。
- 01:30Z：**W19 / E3 vexp 进展**：
  - 原版 A≠B：NaN 输入时 A 返回 NaN、B 返回 +0.0；在原版 kernel 上对 2^32 个输入逐位穷举复现。归入 NaN 类。
  - A≡B_fixed 中 B 侧和 `equivalent` 已证完。
  - NEON 整核的 QCP 要跑 2 小时以上，超过 worker 单次调用的上限，所以由监督者代跑 NEON 前端的开发运行（batch17，开发用的 `--update-lowered`，只写 W19 自己的 lowered 目录，不作为证据）。
  - 两项裁定：(1) 合同里带上 `IntArray::full(mask_table…)`，接受；(2) `_mm256_castsi128_si256` 的高 128 位按 Intel 文档是未定义的，写成 `exists U`，这是对未定义行为的忠实建模，接受为有据的例外。唯一使用它的地方会覆盖这 128 位，已证 `sll_chain_eq`。
- 01:40Z：
  - **NEON 统一库 v1（W31）复检通过并批准**（rc=0），位置 `w31-intr-neon/work/lib/neon/`。未完成项已列在 APPROVAL 里。
  - **W30（x86）**：库和差分测试已完成，交叉核对未完成，原因同样是"子任务"随进程结束被杀，已恢复它在本轮内补完。
  - **W30 已经做出的端到端 NaN 结果**：W02、W27 在 NaN 比特上没有可见差异；W09 只在 beta 为 NaN 时有可见差异，这种输入已被 C-009 排除。
  - **新发现**：gcc -O2 默认会把 W27 的 FMA3 kernel 里 128 位路径的乘加融合起来（`-ffp-contract=fast`）。所以 E3-38 的 x86 一侧也要加 `-ffp-contract=off` 这个前提，已记入 W27 的 APPROVAL。
- 02:05Z：**W32（RVV/HVX 库）第二阶段交付**：自跑 rc=0，22 道门禁全过；RVV 89 条合同、HVX 24 条，逐比特差分 0 失败；交叉核对覆盖 RVV 91 对、HVX 27 个函数。**A1 的结论：W10 不受影响**（原版 RVV kernel 在三种 VLEN 下对全部 2^32 个输入与 Coq 模型比较，观察关系下 0 处不相关，逐位不同的恰好是全部 NaN 输入，只差 payload）；W07 也不受影响（实测）；W22、W08 读代码加引理，不受影响。已开始复检（batch18）。
- 04:10Z：**RVV/HVX 统一库 v1（W32）复检通过并批准**。**W30 x86 库第二阶段交付**（自跑 rc=0；交叉核对 220 个引理文件，无待证项；19 个 NaN lane 反例，都属已延后处理的 P-NaN-bits）。新发现两处合同前提偏弱，都不可达：(1) W07、W09 的移位合同对计数没有下界，kernel 里计数是常量；(2) W09 的 `_mm256_load_ps` 合同缺 32 字节对齐前提，原版用 XNN_ALIGN 保证了对齐。已开始复检（batch19）。
- 05:30Z（会话重启后）：**x86 统一库 v1（W30，含通用辅助库）复检通过并批准**，NEON、RVV/HVX、x86 三套统一库都已批准。W19 的 NEON 前端由监督者代跑完成，新 goal 已写出；运行最后在手证映射处失败，这在预料之中。已恢复 W19 去重配映射、完成 NEON 手证。
- 16:15Z：W19 / E3 vexp 的 NEON 证明全部完成。开发运行里 11 道门禁都为真，B1 扫描 NEON 291 个 VC、0 重复。完整整包运行要 4–6 小时，由监督者在换位置的副本上直接执行（batch20，时限 8 小时）。
- 17:10Z：W26 / transposec 的 SSE 证明全部完成（94 个手证 VC、235 个自动 VC，32 路运行全部 rc=0）；NEON 在 v1.15 下生成成功，QCP 符号执行通过，证明尚未开始。尾后地址前提登记为 C-024，依据 C11 6.5.6p8，不缩小 C 的合法输入域。已告诉 W26 补丁用户已签字，并恢复它去做 NEON 证明和组装包。
- 20:00Z：**W19 / E3-03 f32-vexp 正式批准**。原版在 NaN 输入上不等价，归入 XNN-005 的 NaN 类；A ≡ B_fixed（新登记 V-008），条件是 C-018 和 C-025（多读 3 个 float）。完整运行由监督者执行：rc=0，11 道门禁全部为 true，B1 扫描 1856 个 VC、0 重复。
- 22:30Z：W26 / transposec 整包交付：自跑 rc=0，10 道门禁全过，769 个义务的 Print Assumptions 干净，B1 扫描 1427 个 VC、0 重复；在 C-022 排除的输入之外没有反例。多读条件登记为 C-026。spec.c 里沿用'候选'标记的写法，由 CONDITIONS 做编号映射，避免改 spec.c 后又要重跑。已开始复检（batch21）。
- 22:35Z：W25 / E3-26 qs8-vadd-minmax 交付：自跑 rc=0，G1–G11 全部通过。NEON 原版和 AVX2 原版逐字节相等，条件是 C-027（多读到 round_up(batch,8) 字节）、C-028（params 在 init 能产生的范围内，与 C-003 同类）和 C-018。两条新条件都有 XNNPACK 的依据，监督者直接采纳。完整运行约 3.6 小时，由监督者在换位置的副本上复检（batch22）。
- 22:45Z：W25 的 check.py 对照门禁最低要求缺几项：没有 status.json 和命令行记录，部分运行可能得到 rc=0，difftest 是否在门禁里重跑、反例是否落到 C/QEMU 级都有疑问。已发 MSG-05，要求在 pkg-v2 里补齐。监督者用当前包先做一次复检（batch22b），确认证明本身没问题。
- 00:15Z（11-11）：**W26 / E3-35 x32-transposec（NEON↔SSE）正式批准**，条件是 C-018、C-022、C-024、C-026。监督者从空目录复检：rc=0，10 道门禁全过，B1 扫描 1435 个 VC、0 重复。可信基包括用户签字的两条补丁，以及 R47 的建模假设。
- 00:20Z：W25 交付 pkg-v2：补齐了 status.json/partial、difftest 重跑、反例在 C/QEMU 级复现，以及合同逐字比较（38 个变异全部被拒）。NEON 部分没有在 v2 上跑过。停掉了对 v1 的复检，改为监督者在换位置的副本上跑 pkg-v2 的完整检查（batch23，约 3.6 小时）。C-028 维持'init 能产生的范围'这个口径，不放宽。W25 指出 shift 范围可能比实际需要的更严，这只影响条件的松紧，不影响结论是否成立。
- 04:55Z（11-11）：**W25 / E3-26 qs8-vadd-minmax 正式批准**，条件是 C-018、C-027、C-028。pkg-v2 由监督者跑完整检查：rc=0，G1–G14 全部通过。**E3 正在进行的题已全部收口：14 对批准，另有 1 对被证明不等价。**
- 05:05Z（11-11）：**E1 用 Codex sol 重启的准备已完成**（用户指示）：统一 intrinsic 库只读发布在 `build/e2e3-workers-20261106/intrinsics-v1/`；E1 工作目录 `build/e1-codex-20261111/`（E1-COMMON 写明复用优先和额度纪律，7 个题的 BRIEF，A 和 Bopt 已从 git blob 抽出）；codex 启动器、额度读取器、监视器都已就位；调度服务 e1-scheduler 在 11:06Z 先探测额度，通过后启动第一波 6 个 worker，只做第一阶段 PLAN；同时带硬停保护，用量到 49% 就停掉所有 e1c 进程。额度规则：用到 40% 不再新开，最多用到 50%。
- 11:35Z：E1 Codex 第一波已启动（11:26Z，因 PATH 问题晚了 20 分钟），c01、c02 的第一阶段 PLAN 交付，两者合计约花 1% 的 Codex 周额度。它们按规矩提了统一库补项请求：RVV 8 项（含 vfmacc_vv_f32m4）、NEON 8 项。已恢复 W31（NEON）和 W32（RVV）用 Claude 补库到 v1.1，监督者复检后发布。
- 11:45Z：E1 第一波 6 个 PLAN 全部交付，共约花 1% 的 Codex 额度。补库请求有 6 份，已合并交给 W31（NEON）和 W32（RVV）做 v1.1；c05 和 c07 共同的工具阻塞（三目里的 *p++）交给 W05 做 v1.16 的 R48。在库和规则就绪之前，Codex worker 都停在第一阶段，不耗额度。
- 11:50Z：6 份 PLAN 审完。全部恢复进入第二阶段 a：在原样的 A 和 Bopt 上用 QEMU 复现反例（三种 VLEN）、做 L1 可达性分析、准备差分 harness，不需要等补库。c02 和 c04 预计原版在有限数上就不等价，原因是 Bopt 改了累加顺序。
- 11:50Z（11-11）用户去休息，**夜间 E1 的运行规则**：
  1. W31、W32（补库 v1.1）和 W05（R48）交付后，监督者从空目录复检。库通过后发布到只读目录 `intrinsics-v1.1/`，工具通过后合入仓库，再恢复对应的 Codex worker 进入第二阶段 b（证明）。
  2. 超过 2 小时的完整运行由监督者代跑。
  3. Codex 用量到 40% 不再新开或恢复新题，只做收尾；到 49% 由 e1-scheduler2 自动硬停。
  4. Claude 周额度已用 76%：夜间只在关键节点醒来，不做额外探索。
  5. 新条件、新公理、spec 收窄都写进 PENDING-USER，不自行定；已有依据的 L1 条件（XNN_EXTRA_BYTES、init 能产生的取值）照例由监督者采纳。
- 12:15Z：NEON 库 v1.1（W31，+24 项）复检 rc=0。RVV 库 v1.1（W32，+46 项，含为 c06 预先补的 3 项）交付，已开始复检（batch25）。元组 vfloat32m1x6_t 用平铺数组表示，这是 W32 自己的设计，接受，并在 RULINGS 里补记。
- 12:35Z：**统一 intrinsic 库 v1.1 发布**（只读，`build/e2e3-workers-20261106/intrinsics-v1.1/`）：NEON v1.1（W31，+24 项）和 RVV v1.1（W32，+46 项）都由监督者从空目录复检通过（rc=0）。
- 12:40Z：c01–c04 进入第二阶段 b，统一库钉 v1.1。NaN 类首选在 C-017 下做条件证明；累加顺序不同的（c02、c04）按 vcmul 的做法，两侧分别证合同，再推出形式化反例，修复变体等用户决定；Bopt 的布局和越界问题记为候选 bug。c05、c07 等 R48。
- 12:45Z：c01 发现即使输入有限，中间溢出后乘 0 也会产生 NaN，C-017 不够用。裁定：NaN 类一律改走修复变体 Bopt_fixed（只改钳位，让它传播 NaN；旧包 RVV 侧做过同样的修复），证明 A ≡ Bopt_fixed，不加'中间不溢出'这种没有 XNNPACK 依据的条件。这条同样适用于 c03 等其他题。
- 12:50Z：裁定 c03：不采用'乘数全部有限'这一条件（没有 XNNPACK 依据），改走 Bopt_fixed：钳位改为传播 NaN，并去掉 igemm 跳过 zero 表项的优化；C03-zero-init 有 L1 依据，采纳。裁定 c04：Bopt 读基址前 12 字节，记为 BOPT 候选 bug，B 的合同照实写明。W32 补 v1.2（vmfne、vmfeq、vmerge 类，供 NaN 修复使用）。c01 等 v1.2。
- 13:30Z：c03 的 igemm A 被 QCP 卡在 cast 里的 restrict 上，派 W05 做 v1.17 的 R49（删除 cast 类型名里的 restrict，依据 C11 6.5.4p5 和 6.7.3p8）。c03 另外为 QCP-006 的 do-while 崩溃准备了人工补丁，到时需要用户签字。Codex 用量 7%。
- 13:35Z：**统一库 v1.2 发布**（RVV 的 NaN 检测和选择类 intrinsic，由 W32 补，监督者复检 rc=0）。c01 恢复，开始做 Bopt_fixed。
- 13:40Z：**规则工具 v1.16（R48）复检通过并合入**（夹具 441/441，只有 maxpool 和 argmaxpool 两个变化，从拒绝变为 OK），v1.15 已备份。c05、c07 进入第二阶段 b：NaN 类走 Bopt_fixed，计数截断按 L2 处理（A_fixed 和 XNNPACK 候选 bug）。
- 13:55Z：裁定 c05、c07 的 int k：A 和 XNNPACK（ptrdiff_t）不一致，属于 A 原件的候选 bug（SRC-候选），做 A_fixed，证明 A_fixed ≡ Bopt_fixed。c07 的四行 Bopt_fixed 在 293 个用例上与 A 逐位一致。W32 再补 v1.3（c05 修复要用的 3 项）。Claude 周额度 79%，已提醒 W32 精简，后续大任务转给 Codex。Codex 用量 8%。
- 14:10Z：c07 的 Bopt 也用 int 计数，同样和 XNNPACK 不一致：Bopt_fixed 把计数类型一并改成 XNNPACK 的类型，再证明 A_fixed ≡ Bopt_fixed，计数定义域不受限。c05 情况相同的话照此处理。
- 14:25Z：c04（和 c03）被 QCP-006 do-while 崩溃卡住，累计已 8 例，超过用户 11-07 定的'5–6 例再考虑规则'。已写 PENDING-USER P-QCP006-rule，提议 R50（插入对已初始化局部标量的自赋值），等用户决定。
- 14:30Z：**统一库 v1.3 发布**（W32 补，监督者复检 rc=0）；c05 恢复整核证明。
- 14:35Z：c07 撞上新的 QCP 缺陷，登记为 **QCP-017**（64 位 unsigned 转 signed 时内部构造 2^64 常量失败）。裁定：修复变体的计数改用 size_t，避开这个转换，依据是 XNNPACK 断言 pooling_elements ≥ 1；c05 若遇到同样问题照此处理。
- 14:40Z：**规则工具 v1.17（R49）复检通过并合入**（夹具 447/447，只有两个 igemm 输出变化），v1.16 已备份。c03 恢复，先做不受 QCP-006 影响的部分。
- 15:30Z：c05 遇到 NEON 的 vld1q 读部分未定义输出 cell 的问题。裁定：按 R47 同一类建模假设，把 qcpo_vld1q_f32 推广为允许读部分未定义的 cell，读到的值为任意值，派 W31 做 v1.4，要求精简。Claude 周额度已到 80%：此后只给 Claude worker 小补丁，大任务交给 Codex。Codex 用量 13%。
- 15:30Z：c07 遇到和 c05 同类的尾部问题：整向量加载读了部分未初始化的 cell。等 W31 的 v1.4（vld1q 推广为允许部分 cell 未定义），c07 暂停；如果还要用到 vld1q_u32，就在 W31 这一轮之后补。
- 16:00Z：c03 完成了 Bopt_fixed，44 组差分和钳位语义桥都通过；现在卡在 gemm A 里的 __builtin_expect。派 W05 做 v1.18 的 R51，改写成 (e)，依据 GCC 手册，要求精简完成。Codex 用量 14%。
- 16:05Z：c01 请求的 cn_stride % 4 == 0 有 L1 依据（XNNPACK 按 nr 左移 log2(元素大小) 设置 cn_stride），批准，登记为 C-029；c03 照此处理。c01 恢复整核证明，已实施的 149 项门禁全部通过。
- 17:05Z：**统一库 v1.4 发布**（NEON 的 vld1q_f32 和 vld1q_u32 可以读部分定义的窗口，与 R47 同类建模假设；W31 补，监督者复检 rc=0）。c05、c07 恢复整核证明。
- 17:30Z：c05 遇到中间有洞的输出窗口，v1.4 的前缀/后缀形式覆盖不了。派 W31 做 v1.5：vld1q 按 cell 写成 option，参照旧包 maxpool 的 MPOutput 模型，要求精简。
- 18:00Z：**规则工具 v1.18（R51）复检通过并合入**（夹具 462/462，只有 gemm 的 __builtin_expect 被去掉），v1.17 已备份。c03 恢复。
- 18:05Z：**统一库 v1.5 发布**（vld1q 改为按 cell 写成 option 的 mixed_full 窗口；W31 补，监督者复检 rc=0）。c05、c07 恢复。
- 18:20Z：c03 发现输出行重叠时的有限数反例，候选条件有充分的 L1 依据，批准为 C-030。E1-COMMON 新增：有 XNNPACK 代码依据的条件由 worker 直接采用、继续做，监督者最后统一审，以减少来回。Codex 用量 19%。
- 18:42Z：c07 卡在 qcp_copy_* 的函数体上。裁定：按库合同处理，不展开宏体，用门禁第 6 条（差分测试执行生成的 copy 体）作为证据；已写进 E1-COMMON。Codex 用量 20%。
- 19:50Z：**E1 c02 f32-dwconv-minmax 交付**：原版 A≠Bopt 在三种 VLEN 下都有有限输入反例，已形式化。check.py rc=0，内核 VC 571/571，调用者 VC 18/18，14 道门禁全过。监督者开始复检（batch30）。Codex 用量 23%。
- 19:55Z：c05 的地址域：A 用 uintptr_t 模加法，B 用 char* 加法。裁定采用'双方 C 调用都有定义'作为公共域，登记 C-031（依据 C11 6.5.6p8，与 C-024 同类，不缩小 C 的合法输入域），不做 B 的 uintptr 修复变体。Codex 用量 24%。
- 19:58Z：c01 的嵌套 pointer_offset 匹配问题，裁定用包内的 QCP 策略加可靠性证明解决（不扩大可信基），已写进 E1-COMMON。c01 的 RVV 侧已通过 317/373。
- 20:05Z：**E1 c02 f32-dwconv-minmax 复检通过，按'被反驳'批准**：原版 A≠Bopt，有限数反例来自累加顺序不同，已形式化。复检结果：check.py rc=0，VC 571/571，B1 扫描 0 重复。这是 Codex 阶段第一个正式的 E1 结果。
- 22:17Z：c03 的 gemm A 整核做 QCP 符号执行时以 signal 11 段错误退出，很可能也是 QCP-006（gemm 外层是 do-while），所以 c03 整体都在等 R50。Codex 用量 30%。
- 22:30Z：**用户决定不做 R50**，QCP-006 继续逐个人工补丁、由用户签字。c03（gemm、igemm）和 c04 已恢复，去定稿补丁，交监督者预审后转用户签字。
- 02:50Z（11-12）：**E1 c01 qd8-qc4w 和 c07 argmaxpool 整核完成**（worker 自跑 rc=0：原版 A≠Bopt；修复版在三种 VLEN 下等价），已开始复检（batch31）。c05 撞上 QCP-017，按 size_t 方案恢复。c03 补丁版 QCP 跑 1800 秒超时（rc=124），c04 补丁版在补丁位置之前就被权重加载的资源前提卡住；两者都还不能送签。Codex 用量 38%，接近 40% 的停止线：此后不再开新题，只收尾在做的这几题。
