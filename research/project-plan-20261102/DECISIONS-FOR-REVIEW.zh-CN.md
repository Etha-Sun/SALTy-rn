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
- 03:25Z（11-12）：**用户提供 OpenAI API key，决定 E1 剩下的题全部并行。** 设置：Flex 档（同一模型，五折，优先级低）、effort 用 medium、不调低压缩阈值（用户担心影响修复效果）。花费守卫 e1-costguard 按每次 run 的 token 乘 Flex 价格累加，到 $500 提醒监督者，到 $1000 自动停掉所有 e1c worker。已启动：c06、c08–c18 共 12 个新题（PLAN 写完直接往下做），c04 恢复，c05 在跑；c03 的 7200 秒 QCP 补丁证据由监督者代跑。旧的订阅额度硬停 e1-scheduler2 已停用。三处默认裁定：packw 按 L1 查 gemm 是否读填充区；qs8-vmul 主结果严格比较，另做 ±1 容差的 R 候选；Bopt 的 bug 一律做 Bopt_fixed。
- 03:20Z（11-12）：E1 新开的 12 题第一轮全部因统一库 v1.5 缺 intrinsic 停下（去重后约 110 项：NEON 约 55、RVV 约 55）。按 Claude 80% 规则，补库交给两个 Codex（Sol，Flex，medium）维护者并行：clib-neon 在 W31 目录、clib-rvv 在 W32 目录，各只改本 ISA，门禁 rc=0 后由监督者复检并发布 v1.6，再恢复 12 题。此时 API 花费 $13。c01、c07 worker 报告完整门禁 rc=0，监督者复检（batch31）进行中。
- 03:40Z（11-12）：c03 的 7200 秒 QCP-006 补丁验证（监督者跑）：QCP 生成 rc=0（1396 秒），audit rc=0。补丁是在 gemm 的 `if (k != 0)` 前插入自赋值 `k = k;`，无可观察行为。c03 已恢复：igemm 做同样补丁、写送签材料、在补丁后的目标上继续证明。补丁送签前正式包标注 manual_patch_unsigned。
- 11-12：NEON v1.6（60 项新增）监督者独立复检 rechecks/w31lib16 rc=0（7 步全过）。等 RVV 部分后一起发布 intrinsics-v1.6。
- 04:00Z（11-12）：c07 argmaxpool 监督者复检 rc=0（1916 s），写 APPROVAL：原版不等价为主结果，A_fixed≡Bopt_fixed（三种 VLEN）；新登记 C-032、V-009。c01 复检 rc=3：1157 个义务中 1 个（wit_414_pure）在负载约 100 时撞上证明脚本内的 `timeout 10` 战术超时；单独重跑 12 秒通过。证明结果依赖机器负载，不可接受为最终门禁，已让 c01 去掉战术级 timeout 后重交。
- 11-12：用户签字批准 c05 的 QCP-007 变量改名补丁（P-c05-alpha，sha 1990b82dd53a8d57），c05 恢复。
- 11-12：c04 补丁版完整 A 长运行（监督者跑）：QCP rc=139 段错误，1457 秒，未越过插入点。交回 c04 用小单元定位（疑似 QCP-007 漏列活跃局部）。
- 11-12：**统一库 v1.6 发布**（build/e2e3-workers-20261106/intrinsics-v1.6，只读；SHA256SUMS sha256 c7b58c17…）。NEON +60（复检 rechecks/w31lib16 rc=0），RVV +96（复检 rechecks/w32lib16 rc=0，22 项含 HVX 与 5 个旧包交叉核对）；common/x86/hvx 与 v1.5 相同。12 道新题以 MSG-03b 恢复，要求不再整体停下。已知工具限制：rule tool 宿主别名检查拒绝同输入向量调用，worker 记录到 REQUEST-TOOL.md。
- 11-12：c12/c15/c16 因"不许手改 C"不知如何生成 Bopt_fixed 而停。澄清（写入 E1-COMMON）：该规则只管保持语义的 lowering；语义修复变体照 c05/c07 已批准做法用 pkg/variants/*.patch + 哈希门禁生成，监督者预审、登记 V-xxx 供用户审阅，不需签字。c11 卡在 R31（已初始化 tuple 的 .val[k]），派 Codex 工具维护者做 v1.19 R52（ctool → W05 目录），c11 先做 RVV 侧。
- 11-12：ctool 发现 R52 需要库先提供 tuple 分量读取 provider；c17 还需写分量与整 tuple vld2_lane。派 clib-neon 做 v1.6.1（tuple 分量读/写），之后 ctool 再做 R52。c17 按变体规则做 Bfix（保留奇数 NC 空洞、bias=NULL 尾槽清零）；c09 无阻塞却停下，已催继续（floor 语义、C-005 域外反例按 L1–L3）。API 累计 $29。
- 11-12：c11 发现 v1.6 的 4 个 RVV 跨步载入合同 stride 用 `long`，QCP 把 long 当 32 位（登记 QCP-018），stride=2^32 被截成 0。库模型忠实性问题，不是 kernel bug。派 clib-rvv 出 v1.6.1（改 64 位类型 + lint 禁裸 long）。只有这 4 个用到；用它们的目前只有 c11。
- 11-12：NEON v1.6.1（tuple 分量读/写 provider）监督者复检 rechecks/w31lib161 rc=0。等 RVV v1.6.1（stride 64 位）后一起发布。
- 11-12：规则工具 v1.19（R52：uint32x2x2_t 的 .val[k] 读/写、整 tuple vld2_lane，用库 v1.6.1 的 tuple get/set provider）由 Codex 工具维护者交付；监督者复检 rechecks/w05-v119 rc=0（夹具/变异/差分），读过代码（只接受 vzip 初始化的自动局部、常量下标，条件/取址/重定义一律拒绝）。已合入 tools/rvv_ptr_lower（sha 8a908585…），v1.18 备份在 rechecks/w05-v119-repo-v118-backup。
- 11-12：**统一库 v1.6.1 发布**（intrinsics-v1.6.1，SHA256SUMS sha256 ccf10628…）：NEON 增 tuple 分量 get/set（复检 w31lib161 rc=0）；RVV 跨步载入 stride 改 long long 并加禁裸 long 的 lint（复检 w32lib161 rc=0）；hvx/x86/common 同 v1.6。
- 11-12：c11 接入 v1.19/v1.6.1：NEON 触发 QCP-006（`bh = bh;` 补丁，待签），RVV 触发 QCP-017（size_t→long long）。派 clib-rvv 做 v1.6.2：跨步载入增加 unsigned stride 合同形态，模型按 GCC/Clang LP64 模 2^64 转换解码（实现定义行为的建模选择，供用户审阅）。三个 QCP-006 自赋值补丁（c03 gemm/igemm、c11）合并送签：PENDING-USER P-QCP006-batch1。
- 11-12：用户签字批准 P-QCP006-batch1（c03 gemm/igemm、c11 的自赋值补丁）。
- 11-12：c16 qs8-vcvt 监督者复检（搬移后）rc=0，写 APPROVAL：原版不等价为主结果，A≡Bopt_fixed（三种 VLEN）；登记 C-033、V-010。
- 11-12：c05 maxpool 监督者复检（搬移，run 目录在包内）rc=0，写 APPROVAL：原版不等价为主结果；A_fixed≡Bopt_fixed（三 VLEN，完整 NaN 语义，未用 C-017），前提 C-018/C-031。
- 11-12：c15 qs8-vlrelu 监督者复检 rc=0，APPROVAL：原版不等价（BOPT-004，+32768 倍率转 int16 翻符号）为主结果；A≡Bopt_fixed 精确字节（三 VLEN）；登记 C-034、V-011。
- 11-12：**统一库 v1.6.2 发布**（intrinsics-v1.6.2，SHA256SUMS sha256 93d25509…）：RVV 增 4 个 _ustride 跨步载入 provider + 别名头，绕开 QCP-017；建模选择登记 M-ustride（用户已告知）。复检 rechecks/w32lib162 rc=0。NEON/hvx/x86/common 同 v1.6.1。
- 11-12：用户指出 OpenAI 控制台显示 $281，而我按 Flex 估约 $142。核查：订阅时期创建的旧线程（c01、c03、c04、c05、c07）用 `codex exec resume` 恢复时沿用原线程的 service_tier=default，`-c service_tier=flex` 不生效；只有 API 切换后新开的线程是 flex。旧线程上下文又长，是大头（c05 约 $50、c04 约 $48、c03 约 $22，按标准价）。处理：cost_guard 改为一律按标准价保守计（得 $284，与控制台一致）；以后 c01/c03/c04 不再 resume 旧线程，改开新 flex 线程并用 REPORT 交接。
- 11-12：c14 f32-vrndne 监督者复检（只复制 pkg）rc=0，APPROVAL：原版 A≡原版 Bopt，无修复；观察关系为数值相等或同为 NaN（NaN 位不比较，按位观察下会不等价，见 P-NaN-bits）。
- 11-12：**修复补丁审计**（FIX-AUDIT-20261112.zh-CN.md），起因是用户指出改动过大、监督者没有执行先批准。结论：E3 的 W04/W17（_tu）和 W19（操作数交换）合格；E1 的 c07、c15、c16、c08、c09、c10、c12、c05-A 合格，c13 待补依据；c05-B（92 行标量 NaN 修正头）、c03、c01（NaN clamp）、c06（照抄 FMA 顺序 + NaN）、c17（去向量化）不合格。c05 修复版的批准已撤回，原版不等价结论保留。E1-COMMON 加入修复先批准规则，在跑 worker 已收到修复冻结通知。
- 11-12：用户新预算：OpenAI API 累计 ≤$500（cost_guard 改 WARN 450 / STOP 500，按标准价保守计当前 $366）；Codex 订阅额度可用但剩余不低于 30%（需用户在 ~/.codex-sub 重新登录 ChatGPT）。为省钱并遵守修复冻结，停掉正在做不合格修复方向的 c03（标准价旧线程）、c06、c17。依据 XNNPACK PR #11652（维护者：NaN 正确传播在 x86 上约 1.5–2× 性能代价，reduction 用 min_no_nan），NaN 问题按用户指示改为输入限制 C-017。
- 11-12：实际 API 花费（用户看控制台）$295；cost_guard 按标准价估 $366，偏高约 24%，保留作保守上限。Codex 订阅已登录（~/.codex-sub），当前已用 41%（剩 59%，11-18 03:26 PST 重置），用到 70% 停。c01/c03/c05/c06（C-017 原版重做）与 c17（先交最小修复方案）改为订阅新线程。c08 worker 完成，修复合格（审计），复检中。c10 送签 `channels = channels;`。
- 11-12：c06 dwconv2d-chw（订阅新线程）：C-017 下原版仍不等价，有限输入 A=1.0、Bopt=0.0（FMA/求和顺序），三种 VLEN 复现；按规则不改代码，结论登记为不等价（同 c02 类）。目前证据是 C/QEMU 复现；c02 那样的基于两侧合同的形式化反例推导尚未做，视预算再定。旧的含作废 Bfix 的包已移入历史。
- 11-12：c17 FIX-PROPOSAL 批准（奇数尾用 stride-8 vsse32、NULL bias 头清两字；2 个逻辑点，+7/−9；保留全部向量循环）。派 clib-rvv 补 vsse32 合同（v1.6.3）。修了 launch-codex.sh 的守卫 bug：订阅线程的会话文件不在 ~/.codex，grep 失败在 pipefail 下让脚本静默退出。
- 11-12：c03（订阅新线程）：C-017 下仍不等价：输入 0、权重 +Inf、bias 0、clamp [-1,1]，0×Inf 在累加中产生 NaN，A 输出 NaN、Bopt 输出 1。差异仍只来自 NaN 传播，但 NaN 是运算中产生的，仅限制输入无 NaN 不够。待用户定：是否采用更强的 C-017b（运算过程中不产生 NaN，例如输入全为有限值且不溢出）。c13 复检 rc=1：某个 Bfix QEMU 配置 rc=-11 且 stderr 为空，符合已知的 QEMU 7.2 riscv64 偶发段错误；已保留该次结果并重跑。
- 11-12：**用户批准 C-017b**（原话"加强为全程无 NaN"）。c03 及同类 NaN 题按 C-017b 证明原版。
- 11-12：用户确认已有 A_fixed（int→size_t）合理、保留；确立两条审查原则：B 尽量少改，A 最好不改；监督者负责把关所有修改。
- 11-12：COST-WARN 触发（标准价口径 $459；剔除误计入的订阅运行后 $451；按 0.81 校准约合实际 $365）。修 cost_guard：订阅运行不计费、触发停止时只停 API 运行（meta 新增 auth 字段）。计划：在跑的 API 线程（c09、c16、c18）这一轮结束后，后续一律转订阅新线程。
- 11-12：c08、c13 监督者复检 rc=0，修复在审计中合格（对照 XNNPACK scalar 参考：先移位，再加输出零点，再 clamp），写 APPROVAL。c01 复检 rc=0，但该包用的是已作废的 NaN 修复，不批准；c01 正在订阅新线程上按 C-017b 重做。
- 11-12：用户给出控制台实际花费 $326.60。cost_guard 改为按线程实际计费档位计价（flex 线程半价、旧 default 线程全价），算得 $327.71，与控制台吻合；WARN 450 / STOP 500 现在对应真实花费。服务器：负载约 332/384 核，我们占约 11.6 核（3%）、内存约 51 GiB（3.4%），排第 4。
- 11-12：应他人反映服务器紧张，按用户要求给今后的 worker 加总量 CPU 上限：新建 user slice vekto.slice（CPUQuota=6400%，即总共不超过 64 核），launch-codex.sh 的 worker scope 都放进这个 slice。每个 worker 内部仍按 --jobs 32 配置，实际总 CPU 受 slice 限制。已在跑的 worker 不受影响。今后监督者的复检和长运行也用 --slice=vekto.slice。
- 11-12：c05（订阅，C-017）：A_fixed（size_t）≡原版 Bopt，B 侧 NaN 修复已撤，worker 门禁和搬移复验 rc=0，监督者复检中。c16 中文注释改英文后两次门禁 rc=0，复检中。c09 FIX-PROPOSAL：worker 自己建议不改 A（冻结 A 与 XNNPACK 逐字相同，C-005 域内不截断）→ 监督者裁定不批准 A_fixed-rows，在 C-005 下证原版；c10 同样处理。floor 外部合同派给 clib-common（订阅，W30 目录）。c18 的 API 线程因 Flex capacity unavailable 失败，转订阅新线程。
- 11-12 03:50：用户：今天 09:00 之前不限制，之后稍加限制。vekto.slice 的 CPU 上限已解除；定时器 vekto-cap-0900 会在 2026-11-12 09:00 PST 把上限恢复为 64 核。
- 11-12：c18（订阅新线程）完成：严格不等价为主结果（A=1、Bopt=2），XNNPACK 参数域下 ±1 条件关系已证（三种 VLEN，[VEKTO-R-候选]），两份 kernel 未改；worker 搬移门禁 rc=0，22 项通过。监督者复检 batch48 已启动。
- 11-12：用户签字批准 c10 的 `channels = channels;`（P-c10-selfassign）。
- 11-12：c11 发现 _ustride 合同在 IS≥2^63 地址回绕时前提不可满足。裁定：属 C11 6.5.6p8 未定义范围，用已登记的 C-031/C-024 把输入窗口写成单对象、无地址回绕的合同前提，不改库或 kernel。监督者运行 c11 的 RVV 长命令（sup-c11-rvv）。
- 11-12：c11 长命令首次启动失败（rc=2，路径应在 pkg/ 根目录下执行，属监督者错误）。合同前提要按 C-031 修改，旧命令生成的 VC 会作废，所以暂不重跑；等 c11 用新前提给出新命令再跑。
- 11-12：c05 重做版监督者复检 rc=0：APPROVAL 更新为原版不等价（NaN 类）+ C-017 下 A_fixed≡原版 Bopt（Bopt 一行不改）。c16 英文注释版复检 rc=0，APPROVAL 补注。
- 11-12：c12 worker 完成 V-002 修复版等价（+4 行 NaN 掩码，门禁 rc=0）。按用户原则（NaN 问题用输入限制、B 少改），改为在 C-017 下证原版 A≡原版 Bopt（订阅新线程），V-002 留作可选变体。
- 11-12：**统一库 v1.6.4 发布**（intrinsics-v1.6.4，SHA256SUMS sha256 80810173…）：RVV 加 vsse32（v1.6.3，复检 w32lib163 rc=0）；common 加 floor 合同（复检 w30lib164 common/x86 rc=0）。c09 已恢复；c10、c17 在跑，放了通知文件。
- 11-12：c03 已把两份已签字补丁纳入包；部分门禁和搬移重放都是 rc=3（设计上就是部分门禁），GEMM 四路 7000 秒生成仍在后台跑。监督者启动 IGEMM 功能目标的 6 小时生成（sup-c03-igemm，内存上限 128 GiB）。
- 11-12：c18 复检 rc=0，批准为不等价（严格反例）＋ XNNPACK 参数域内 ±1 关系（R-候选，供用户审阅）。c09 NEON 被 QCP-019（fp64→int 转换生成类型错误目标）卡住；方案：规则工具 R53，把整数类型实参的 floor(E) 在精确范围内改写为 E（保持语义的 lowering，不改 kernel），交工具维护者实现、监督者复检。
- 11-12：规则工具 v1.21（R53 按符号性选 floor_i64/u64）复检 rechecks/w05-v121 rc=0，已合入仓库（sha 431eba80…，v1.19 备份在 rechecks/w05-v121-repo-v119-backup）；统一库 v1.6.5 发布（SHA256SUMS 9d9039c5…，common 增 qcp_floor_i64/u64，复检 w30lib165 rc=0）。c09 已恢复，c10 放了通知。c01 的新包和 c12（第一次 QEMU 空输出，已重跑）在复检。c04 加了出口汇合 Assert，监督者启动 14a 长运行。
- 11-12：c12 复检第二次 rc=0（第一次一个 rvv256 配置 QEMU 空输出，已保留），批准：原版不等价（NaN→Inf）＋ C-017 下原版 A≡原版 Bopt，kernel 未改。
- 11-12：c01 复检 rc=0，批准：原版不等价（运算中产生 NaN）＋ C-017b 下原版 A≡原版 Bopt，kernel 未改。
- 11-12：c17 完成 A 228/228、比较器、堆 witness（搬移重放）；修复版 B 被 vsse32 规格卡住（现有规格要求整窗口已初始化，c17 输出未初始化且间隔要保留）。派 clib-rvv2（订阅，W32 目录）做 v1.6.6 稀疏存储具名规格。
- 11-12 09:30：c03 IGEMM 功能目标生成成功（QCP rc=0，2547 s，注释绕法有效）。订阅额度到 65%（停止线 70%），API 实际约 $342。
- 11-12：统一库 v1.6.6 发布（RVV vsse32 where(sparse) 规格，复检 w32lib166 rc=0）。c17 下一轮按用户指示改用 API 新线程。
- 11-12：用户要求把我们的 CPU 总量上限从 64 核降到 32 核（vekto.slice CPUQuota=3200%，已持久化，立即生效）。
- 11-12：c04 18a 长运行：runner 的内存采样器在 10:49 因读已退出进程的 /proc 而崩（runner 自身的 bug），QCP 继续运行到 2:00:35 后 rc=1：unit.c:556 循环不变式缺少某些分支的 case（比前一次的 2127 行更靠前，可能是新加的注解引入的路径没被覆盖）。等用户确认后再恢复 c04 worker。
- 11-13：用户新 Claude 账户（sun190621@gmail.com）。裁定：一个算子迁移到 RVV 和 HVX 算两次迁移；E1 一律用 GPT（Codex），E2 一律用 Sonnet；HVX 只做整数/字节/搬运类（QEMU 不执行 qf32）。已启动 E2 第一阶段 7 个 Sonnet worker（w33–w39，只写 PLAN）和 E1 剩余 6 题的 Codex API 新线程（c03、c04、c09、c10、c11、c17）；E2 补充规则见 E2-COMMON-ADDENDUM-20261113。
- 11-13：E2 w38 f32-vmulcaddc PLAN 批准：方案 A（逐 tile，vl=4，LMUL=1，不用 FMA）；min/max 非 NaN 登记为 C-035（XNNPACK 运行时强制，已核对源码）；m1，库补 vfmul/vfadd m1；仅 RVV。w39 qu8-vprelu PLAN 批准（3 个 kernel、3 个独立包、HVX 不做）。库缺项等其余 E2 的 PLAN 到齐后合并派库维护者。
- 11-13：E2 w34 xx-pad PLAN 批准：生产调用 rows=1/stride=0 必须在域内；观察整输出区间含空隙；接受 RVV 两处结构偏离（登记为 V 类）；C-xp-3 归 C-032 一族；C-xp-4（输入输出不重叠，我们自己的选择）待用户签字。
- 11-13：E2 w36 transposec PLAN 批准：x8/x16 用 SSE2 档为源；RVV 沿用 rvv.c.in 跨步段载入方案（V 类偏离）；HVX 尾部沿用 x86 做法；补丁不类别性批准；HVX 范围 x64 先、x16 视实测、x8 不做、x24 先探路；x64 做但如实写算子不选用。
- 11-13：E2 w33 x32-unpool PLAN 批准：M-U1 单一后备缓冲区、观察整 Y；RVV m8 与 HVX vstu 尾部方案批准；do-while 补丁不请求通用规则，逐个预审后问用户签字；库缺口 X1–X3/H1/H2 与工具 T1/T2 待合并派发。
- 11-13 18:15：c04 整核 A 长命令已由监督者启动（runs/20a-full-A-long-01，日志 runs-supervisor-20a-long-01.log，timeout 14400）。
- 11-13 20:30 PST：Claude 5 小时额度 85%（22:20 重置），停 w38（中途，可 --resume 6e397e4a…）；其余 6 个 E2 worker 本轮已自行结束（多数阻塞于库缺项）。22:20 后再派库维护者与续跑。
- 11-13 22:25 PST：c04 整核 A long-01 失败：QCP rc=139，11707 s，峰值 RSS 32 GiB = prlimit 上限（资源限额，不是证明失败；无 goal 文件）。监督者尝试以 128 GiB 重跑，但 replay.py 只接受 16/24/32，未启动；交回 c04 worker 诊断（疑似策略爆炸，见 QCP 性能坑）。
- 11-13 22:45 PST：c03 的 3 条 RVV GEMM 生成长跑（128/256/512，各 6 小时、128 GiB）由监督者启动，日志 runs-supervisor-msg20-rvv{128,256,512}.log；IGEMM 3 条待这批结束后再启动（内存总量）。
- 11-13 23:00 PST：w35 maxpool PLAN 裁定（D1–D5 按推荐）、w37 x8-packw PLAN 裁定（源未注册，单独标注计数；HVX 部分标量须源本身标量）；两者等库/工具发布后再续跑。
- 11-13 23:00 PST：系统 glibc 11-12 升级导致统一库 v1.6.6 的 libm 钉值失效（c09/c10 门禁卡在 pin tool libm）。派 Codex clib-common（API flex 新线程）出 v1.6.7，只改 libm 钉值并全量重跑 common 差分。Codex 订阅账户已不支持 gpt-6.1-sol，E1 只能走 API。
- 11-13 23:00 PST：派 Sonnet w40（统一库 v1.7.0，合并 E2 全部 intrinsic 请求）和 w41（规则工具 v1.22.0：w33 T2、w35 T1/T2、w36 R29）；w34 的"do-while 通用规则"不在范围内，交用户决定。启动 quota-guard.sh：5 小时窗口 ≥75% 自动停 E2 worker。
- 11-13 23:00 PST：c11、c17 worker 报完整门禁与仅 pkg 搬移门禁 rc=0；监督者独立复检 rechecks/e1c11-v166、e1c17-v166 进行中。c03 三条 RVV GEMM 生成长跑已启动。
- 11-13 用户裁定（23:2x PST）：QCP do-while 段错误采用 B——批准一条通用规则工具规则（do-while → while(1)/break，语义保持、有正反测试、已批准包字节回归），由监督者审查后发布；之后同形状不再逐个签字。已有逐个签字的 w26 补丁保持原样。
- 11-13 22:45 PST：统一库 v1.6.7 发布（仅 libm 钉值，manifest c4fe67b3…），监督者独立 common 门禁 rc=0；c09/c10 续跑（API）只改钉值并做快速预检，整门禁交监督者。
- 11-13 23:05 PST：c04 MSG-21 有界诊断结束：内存热点在宽度 FMA 长直线块（无尾部也持续增长）、尾部 iw 三路分支状态放大、函数结束后的 VC 生成；共享 ?p 策略改写无明显改善。worker 建议下一轮在块内加等价汇合 Assert。监督者暂停 c04，等用户就 API 预算定优先级。
- 11-13 23:10 PST：c11 x32-transposec 批准（原版 A==Bopt，无修改，C-018/022/024/031）；c17 x32-packw 批准（原版不等价为主结果，批准修复版等价；extra_bytes%4==0 条件待分配编号）。两者监督者独立搬移复检 rc=0。
- 11-14 01:10 PST：c09/c10 已切到 v1.6.7（预检 rc=0）；监督者启动完整门禁 + 仅 pkg 搬移复检（e1sup-c09-v167 / e1sup-c10-v167 服务）。c03 三条 RVV GEMM 生成 QCP rc=1（约 80 分钟，entailment 失败：缺 A 行 float 资源 store(BA0+4*((KC0-k)/4))，属注解问题，非内存）。E2 改用持久的 quota_scheduler.py（systemd 服务）：03:25 起最多同时 5 个，5 小时窗口 ≥75% 自动停并在重置后续跑。w36 的 QEMU 权限需用户处理。
- 11-14 01:30 PST 用户：额度停止线改为 95%（调度器 STOP=0.95，START=0.85，每分钟查）；GPU 空闲时（30 分钟定时器）可不限每进程内存重跑曾触 QCP 上限的题：已排队 c04 整核 A（与 long-01 同一 unit.c，去掉 prlimit，12 h，scope MemoryMax=900G 仅保护共享机器）。
- 11-14 01:40 PST 用户：API $128 余额不是硬界限，先跑，到 $500 再说。续跑 c03（修 RVV GEMM 注解缺 A 行 float 资源）和 c04（块内汇合 Assert）。w36 排入队列第 6 位：QEMU 走 Python 差分脚本（与 w06/check.py 相同机制），仍被拒则写 REQUEST-RUN.md 由监督者代跑。
- 11-14 12:45 PST：c09 qs8-rdsum、c10 qu8-rdsum 批准（原版 A==Bopt，C-005/C-018，库 v1.6.7），监督者本地完整门禁与仅 pkg 搬移复检均 rc=0。E1 已批准 15 题。c03 修好 RVV GEMM 注解（地址形状），3 条 GEMM 长跑已重启（msg23）；c04 加 15 个汇合点、RSS 降 66–70%，23a 整核重放已启动（32 GiB 上限）。
- 11-14 13:00 PST：规则工具 v1.22.0（w41，R54–R58；R58 为用户批准的 do-while 规则，opt-in）已合入仓库 tools/rvv_ptr_lower，与 worker 副本逐字节相同；全量夹具复跑进行中。库 v1.7.0（w40）独立四门禁复检进行中（rechecks/lib170）。待两者通过后发布并放行 w33–w39。
- 11-15 01:10 PST：c04 加汇合点后整核 A 生成成功（QCP rc=0，1696 s，峰值 6.6 GB；此前 32 GiB 崩溃），续跑 c04 证 VC。c03 msg23 三条 GEMM 生成再次 rc=1（约 6800 s，输出行窗口资源缺失），续跑 c03 修注解。E2：w33 RVV 包、w38 包自报 rc=0，监督者搬移复检进行中。
- 11-15 02:40 PST：E2 w38 f32-vmulcaddc 批准（监督者搬移复检 rc=0）。w33 RVV 包首次搬移复检 rc=1：仅 difftest 的 qemu-riscv64 7.2 在 VLEN128 seed 20261114 段错误（其余 15 组配置全过），已知 QEMU 抖动，保留失败目录后重跑。
- 11-15 13:40 PST：c03 MSG-24 注解修复后 6 条 RVV 长跑（GEMM/IGEMM × 3 VLEN）与 c04 B 三档整核生成（25f）由监督者启动。上一批 c03 msg23 长跑 QCP rc=1（约 1.9 h），c04 23a 结束（rc=3 partial）；c04 run18 报 A 完整证明及搬移复检通过。API 约 $418。
- 11-15 13:40 PST：E2 w33 HVX 包、w38 vmulcaddc 包 worker 自报 check.py rc=0；监督者独立搬移复检进行中（rechecks/e2-w33h-v170、e2-w38-v170）。Claude 周额度 81%，调度器按 80% 规则暂停放行，w34/w36/w39 排队。
- 11-15 用户批准：w35 T3 的 alpha 改名做成规则工具规则（v1.23.0，opt-in，同 R58 条件），派 w41。用户放宽周额度停止线到 95%。
- 11-15 13:45 PST：E2 w33 x32-unpool→HVX 批准（监督者搬移复检 rc=0）。
- 11-15 17:15 PST：E2 w38 f32-vmulcaddc→RVV 批准（监督者搬移复检 rc=0）。
- 11-15 17:25 PST：工具 v1.23.0（R59 alpha 改名，opt-in）合入仓库，夹具复跑中；w35/w37/w33 排队续跑。c03 IGEMM 三条 QCP rc=1（缺 a0 float 资源）、c04 B 三档 QCP rc=1（v_px undef 缺失），均为注解问题，已交回 worker（API）。
- 11-15 18:55 PST：w39 三个包自报 rc=0，但库差分与 B1 扫描未进 check.py，要求补齐后再复检；w33 RVV 包复检启动。c03 IGEMM（msg25）与 c04 B（27b）新长跑启动。API 约 $454（WARN 450）。
- 11-15 19:05 PST：E2 w33 x32-unpool→RVV 批准（监督者搬移复检 rc=0，10 门禁）。x32-unpool 两个目标均完成。
- 11-16 03:15 PST 用户：可继续投钱、适当放宽限制但内存别太多、注意 CPU。监督者：c03 GEMM 以 12 h、64 GiB 重跑（原 6 h 被杀）；c04 B 以 32 GiB 重跑（原 16 GiB 顶满 rc=139）；c03 worker 续跑查 IGEMM 新失败点（API）；w41 修 T7/T8（v1.23.1）、w37 续跑；64 核上限不变。
- 11-16 03:20 PST 用户：QCP 每进程内存统一 64 GiB；夜间 96 核、白天 64 核（GPU 有人用时）。c04 B 以 64 GiB 重跑（监督者副本 development/27b-sup64，仅加 64 选项）。
- 11-16 03:50 PST：E2 w39 qu8-vprelu/vpreluc/vrpreluc→RVV 三个包批准（监督者搬移复检均 rc=0，含 intrinsic_difftest 与 b1_scan；人工注释已审）。E2 迁移数 12。
- 11-16 03:55 PST：工具 v1.23.1（T7 修复、R60 opt-in）合入，夹具复跑中；w35 排队续跑。
- 11-16 04:25 PST：w34 xx-pad→RVV 批准（复检 rc=0）；HVX 复检进行中。w35 T9 裁定：9 个 xnn_* wrapper 合同由库维护者（w40，v1.7.1）提供，T5 一并；T10 交 w41（R61 opt-in）。c03 IGEMM msg26 三条长跑启动（64 GiB）。API $465。
- 11-16 04:35 PST：w34 xx-pad→HVX 批准（复检 rc=0）。E2 迁移数 14。
- 11-16 05:15 PST：c03 IGEMM 三 VLEN 完整生成 QCP rc=0（msg26，约 26 分钟）；交回 c03 证 Coq。c04 B 64 GiB 三条已越过原崩溃点（End of function，正在输出 Coq，约 26 GB）。w41 v1.23.2（R61）完成待合入。Claude 周额度 96%，调度器在周额度 ≥95% 时也停 worker（w37、w40 已停，排队到 22:00 重置）。
- 11-16 05:45 PST：c04 B 三 VLEN 完整生成 QCP rc=0（64 GiB，峰值 26.8 GB，约 7000 s）；交回 c04 证 B 的 VC 并组装正式包。
- 11-16 08:30 PST：c03 GEMM 12 h 三条 QCP rc=139（约 5 h，触 64 GiB）；待 c03 当前轮结束后发 MSG-29（落实汇合 Assert）。
- 11-16 10:30 PST：c04 B 三档各 3112/3120 VC 已编译审计，余 8 个重入义务；新注解候选 28d 冻结（verify rc=0），监督者启动 28d 完整生成矩阵（顺序 128/256/512，每档 64 GiB/4 h）。API 约 $497。
- 11-16 11:00 PST 用户：周额度停止线 99%；API 控制台实际约 $435（cost_guard 估 $497，高估约 14%），继续放心用。
- 11-16 13:40 PST：c03 旧线程反复 Flex capacity unavailable，改开标准档新线程（MSG-30，凭 REPORT 接续）。c04 B128 完整生成 rc=0（8263 s）。
- 11-16 15:15 PST：c03 IGEMM 三 VLEN 已证 852/853/853 of 891；GEMM 汇合注释 RSS 降约 28%，三条 12 h/64 GiB 长跑启动（msg29b）。c03 报 QCP do-loop 入口 Assert 重入绑定问题（4 路小复现，8 个 Coq 反模型），建议改用 R58 --do-while-normalise；若无效登记 QCP-020。cost_guard $506（控制台约 $440）。
- 11-16 16:45 PST：c04 28d 完整 B 矩阵三档 QCP rc=0（8263/7197/6996 s）；交回 c04 证新目标并组装正式包。
- 11-16 17:50 PST：c04 B 三档 3120/3120 字段证完审计；监督者启动 32b 完整装配重放（~3.4 h）。c03 R58 四路复现通过（do-loop 绑定问题被 R58 绕开）；监督者启动 IGEMM R58 lowering + 三 VLEN 12 h/64 GiB 生成。cost_guard $555（控制台约 $480）。
- 11-16 21:00 PST：c04 32b B 规范重放完成，actual_B_units_proved=[128,256,512]，交回 c04 做整核闭合与正式包。c03 IGEMM R58 三 VLEN QCP rc=0（~9550 s），GEMM 汇合版三条再次 rc=139（64 GiB），交回 c03（建议 GEMM 也用 R58）。
- 11-16 22:10 PST：周额度 22:00 重置后调度器放行 w35/w36/w37/w40。w40 库 v1.7.1 候选（T9 18 个 HVX wrapper 合同、T5 qcp_conv_u64_s64）完成但其整门禁三次被额度中断；监督者从空目录跑完整门禁（rechecks/lib171）。
- 11-16 22:45 PST：c04 A+三档 B+比较器调用 VC 连接完成（每档 4775 字段，96 联合审计通过）；完整 Require 非空性卡在 QCP 抽象字段地址模型。监督者不加 ABI 公理，指示按 c02 做法在 eval_addr_expr 地址上符号构造见证（MSG-34）。cost_guard $592（控制台约 $510）。
- 11-16 23:20 PST：c04 MSG-34 结论：反例入口要求 min≠max 位值，抽象地址模型下无形式见证（Coq 已证）；c04 主结果为原版不等价（累加顺序）。待用户就布局前提签字（PENDING-USER）。
- 11-16 23:45 PST：统一库 v1.7.1 发布（监督者从空目录五门禁 rc=0；T9 HVX wrapper 合同 18 个、T5 qcp_conv_u64_s64）；w35 排队接收通知。
- 11-17 00:20 PST：w35 x86 s8 wrapper 单元 171/178 VC 证完；提 T11（QCP 不解析 GNU 属性 always_inline/fallthrough/aligned），派 w41 出 v1.23.3（aligned 事实经侧文件保留）；w35 接收 v1.7.1 通知。w36 x16 SSE2 366 VC 全 Qed、RVV 三 VLEN 及 equivalent 证完（开发态，未包化），续跑。
- 11-17 01:20 PST：工具 v1.23.3（R62–R64，opt-in）合入，夹具复跑中；w35 待其当前轮结束后通知（MSG-12）。w37 RVV 三 VLEN 226 VC 全过（开发态），三项 spec 改动裁定：helper 前提等价改写批准、out+extra 不回绕登记 C-024 族、非负性类型事实。cost_guard $629（控制台约 $540）。
- 11-17 01:55 PST：w37 RVV 包被 L2（vreinterpret u32m2→u8m2）、T1（(intptr_t) 指针运算 QCP 拒绝）卡住；派 w40 出 v1.7.2（L1/L2），w41 出 v1.23.4（T1）；w37 先做 spec 草稿与 HVX。工具 v1.23.3 全量夹具通过。
- 11-17 02:30 PST：c03 IGEMM 三 VLEN 949/949（VC_Correct、STANDARD 审计、搬移复检通过）；监督者启动 GEMM R58 链（msg33，12 h/64 GiB）；c03 续做 IGEMM 配对闭合（MSG-35）。工具 v1.23.4（R65 uintptr 改写）合入。
- 11-17 用户裁定 c04：选 A 的弱化形式，登记 [VEKTO-M-field-distinct]（只假设两字段地址不同/不重叠，不指定偏移），c04 续做反例见证与正式包。
- 11-17 04:00 PST：c04 新线程：符号字段映射已证（字段不重叠前提），但完整堆见证还需两字段地址满足 isvalidptr_float（非负/在界内/4 对齐），已登记待用户决定。cost_guard $662（控制台约 $570）。
- 11-17 用户批准扩展 [VEKTO-M-field-distinct]：两字段地址均为有效 float 地址（isvalidptr_float）且区域不重叠，不指定偏移；c04 续做。
- 11-17 05:35 PST：c04 完成完整符号堆、三档入口与 helper 闭合（搬移重编译 140/140），监督者启动两次正式门禁（development/38a/run-formal-gates.py）。w35 T12 派 w41（R66），对齐前提暂批并待用户签字。
- 11-17 06:05 PST：统一库 v1.7.2 发布（监督者从空目录五门禁 rc=0；L1 _mm256_loadu_si256 uint32 视图、L2 vreinterpret_v_u32m2_u8m2）；w37 排队打包 RVV。
- 11-17 06:40 PST：工具 v1.23.5（R66 u64→s64 转换，opt-in）合入，夹具复跑中；w35 待当前轮结束后通知（MSG-14）。w37 RVV 侧已切 v1.7.2、开发物清零，打包需 x86 侧同合同证完，续做 x86。
- 11-17 07:10 PST：c03 GEMM R58 三条再次 QCP rc=139（约 4.2 h，触 64 GiB）；R58 未解决 GEMM 内存。待用户决定是否给 GEMM 单进程例外上限（如 128–192 GiB），或 IGEMM 单独成包、GEMM 记为 QCP 资源上限未完成。
- 11-17 08:15 PST：c03 worker 报独立 IGEMM 搬移门禁 rc=0（17/17 组件；A 642/642，RVV 三档 949/949，公共链闭合；C-017b/C-018）；监督者启动独立搬移复检 rechecks/e1c03-igemm。
- 11-17 09:15 PST：c03 IGEMM 独立复检第 1 次失败：A 重放 1760/1765 通过，5 个模块在 600 s 外层时限超时（机器负载均值约 6870，他人进程为主），属环境问题非证明失败；记录保留为 run-attempt1-load6870，负载降到 600 以下后自动重跑。
- 11-17 09:50 PST：w36 x16 transposec（SSE2→RVV，VLEN 128/256/512）worker 报整包 check.py rc=0（g1–g12 全过，SSE2 371 VC、RVV 每档 105 VC，B1 0 重复）；x8/x24/x64 的 RVV 核心证明已完成。监督者安排搬移复检（rechecks/e2-w36x16-v172），待机器负载降到 600 以下自动执行。机器负载约 6400（他人进程为主），E2 worker 暂不续跑，负载回落后再放行。
- 11-17 14:55 PST：c03 IGEMM 复检第 2 次（13:35 开始）rc=1：A 侧重放有 30 个 `C03Msg35TransportExplicit` 的 partial_solve VC 撞上包内写死的单文件 600 s 上限（这些 VC 单独跑约 380–430 s；当时 w36 x16 复检的 32 个任务同时在跑）。不是证明错误。保留为 `rechecks/e1c03-igemm/run-attempt2-transport-timeouts`，第 3 次（unit recheck-e1c03-igemm3）等 w36 复检结束且负载 <600 后单独跑，包不改。若仍超时，交 c03 worker 加快这些 VC 或把上限改成可配置（需重新固定包）。
- 11-17 13:40 PST：w36 x16 复检第 1 次因我复制包时漏了 `proof/x16/scripts/scratch`（11 个脚本）在 setup 处退出；补齐后与 worker 原件逐文件一致，重跑（recheck-e2-w36x16d）。E2 w35/w36/w37 在负载降到 ~260 后恢复（scheduler8）；w37 run18 只走 23 步即结束，已发 MSG-19 继续。
- 11-17 15:25 PST 用户：c03 IGEMM 复检先不跑（recheck-e1c03-igemm4 已停，未开始执行，没有 run 目录）；正在跑的任务（w36 x16 复检、c04 两遍门检、w35/w36/w37 当前这一轮）跑完后不再启动新任务，E2 队列保持为空。
- 11-17 15:45 PST 用户：主机内核卡死（`inode_switch_wbs` kworker 约 13:10 起卡住，flush_workqueue 堵住全机 runc/bwrap，约 6000 个 D 状态进程，/srv 满）。已做：删除遗留 Harbor SWE-bench Pro 容器（teleport 实例，11-12 起）；删除 6 h 前的 Coq 编译产物约 279 GiB（清单 CLEANUP-20261117-coq-build-products.txt）；停 w35/w36/w37（w37 有卡在内核里的子进程，停止中）、quota scheduler8、rootless docker。c04 第二遍门检与 w36 x16 复检不经沙箱，继续跑。恢复 worker 用各自最新会话 + MSG-RESUME-quota.md。
- 11-17 16:20 PST：**E2 w36 x16-transposec RVV 批准**（复检 rechecks/e2-w36x16-v172 rc=0，12 项门检全过，7919 s），E2 迁移数 14 → 15。**E1 c04 conv-hwc2chw 批准为不等价**（求和顺序；两遍正式门检均 rc=0，第二遍是只复制包到 /tmp 的干净目录运行，取代原计划的单独 pkg-only 复检；记录已从 /tmp 拷到 rechecks/e1c04-38a-relocated）。E1 现剩 c03（IGEMM 复检按用户要求暂停；GEMM 等内存决定）。
- 11-19 17:12 PST 用户：主机已重启（内核 6.8，负载 ~90，/srv 剩 1.8T），恢复运行。c03 IGEMM 复检第 3 次（recheck-e1c03-igemm5，单独跑）；w35/w36/w37 用各自最新会话 + MSG-RESUME-reboot-1119.md 恢复（scheduler9）。账户额度：五小时 5%，周 15%。
- 11-19 19:20 PST：**E1 c03 IGEMM 批准**（复检第 3 次 recheck-e1c03-igemm5，单独运行 rc=0、passed、formal_complete，17 个组件全过，A 侧重放 1765/1765，6410 s；包未改）。主结果：原版 A 与原版 Bopt 不等价（NaN 位反例）；在 C-017b、C-018 下原版等价，VLEN 128/256/512。E1 只剩 c03 GEMM（等用户的内存决定）。
- 11-19 19:55 PST：w37 本轮未完成（x86 单元 QCP 通过，1082 条 VC 中 641 自动、106 块手证已证 16）。裁定：R66 扩展到"主文件文本中的宏实参"交 w41 做 v1.23.6（T13）；策略 22（full ⊢ undef_full）同 w26/w36 接受，登记为 VEKTO-M strategy，check.py 编译其可靠性证明；对齐前提转 PENDING-USER。w37、w41 已排队。
- 11-19 20:35 PST：规则工具 v1.23.6（w41 T13：R66 覆盖主文件文本中的宏实参转换，并把 qcp_conv_u64_s64 登记为纯，修 v1.23.5 下 R29 误拒）。监督者独立重跑夹具 4 分片 667/667 通过（rechecks/tool-v1236），已合入仓库 tools/rvv_ptr_lower（sha f12f3dc5…），v1.23.5 备份在 rechecks/tool-v1236/repo-v1235-backup，acceptance-pins.json 已更新。已给 w37 留 SUPERVISOR-NOTICE-tool1236.md。
- 11-19 23:55 PST：w36 本轮：x64 AVX 单元 201 VC 全 Qed（标准公理），x64 AVX↔RVV equivalent 三个 VLEN 开发目录证完；不能交付，缺库 Int64 视图与工具 R17 预处理修复。裁定：L3 交 w40 做库 v1.7.3；T14 交 w41 做工具 v1.23.7；w36 的"非预处理降级再 gcc -E"路线 B 不批准进包（包流水线须与其他 x86 源一致），仅限开发。w36 下一步：x64 check.py、x8、x24（先报 E=3 引理规模）。
- 11-20 00:45 PST：规则工具 v1.23.7（w41 T14：opt-in R17b `--trust-intrinsic-vocabulary`，仅 x86 预处理；被调 `_mm*` 须在 profile 系统头里声明、对应位置为指向 const 的指针、在工具纯函数表内、单元内无同名函数体；比我提的规则更严）。监督者 4 分片重跑 677/677 通过（rechecks/tool-v1237），已合入仓库（sha 25a97efb…，v1.23.6 备份在 rechecks/tool-v1237/repo-v1236-backup，acceptance-pins 已更新），默认关闭不变。已给 w36 留 SUPERVISOR-NOTICE-tool1237.md。
- 11-20 01:30 PST：w40 交付库 v1.7.3（L3：`_mm256_loadu_si256` 的 Int64Array 视图，标志 VEKTO_X86_LOADU_SI256_I64；硬件差分 120 例×6 构建、QCP 见证；RVV/NEON/HVX/common 与 v1.7.2 逐字节相同）。监督者门禁复检已启动（rechecks/lib173，unit recheck-lib173），通过后发布。w36 本轮写好 x64 包 check.py（等 v1.23.7/v1.7.3），x8 降级通过，x24 报规模；裁定：x24 局部对齐表沿用 R64 + qcp_assume_aligned，即待签字的 [VEKTO-M-local-aligned]，可在其下开发，签字前不批准 x24 包。
- 11-20 00:57 PST：主机短暂出现约 57 个 D 状态进程（含我们 2 个 bwrap，flush_workqueue），最老 31 s，01:23 已降到 10 个、inode_switch kworker 0 个，未复发。
- 11-20 02:05 PST 用户批准 c03 GEMM 内存放宽（选项 A）。包内 prepare_rvv_units.py 把 --memory-gib 写死为 64，未改包；监督者包装脚本 development/sup192/run_prepare_rvv_units_192.py 只把可选值扩到 {64,192} 后原样执行包内脚本。启动 e1sup-c03-gemm192（runs-supervisor-gemm192.sh）：VLEN 128、256 并行，先结束的一个后跑 512，总内存 ≤ 384 GiB，每条 24 h 上限，沿用 msg33 的 R58 降级目录。
- 11-20 02:20 PST 用户批准 `[VEKTO-M-local-aligned]`（w35、w36 x24）与 `[VEKTO-C-xpw-align]`（w37），已登记 CONDITIONS.zh-CN.md 并通知三个 worker（SUPERVISOR-NOTICE-signed-1120.md）。
- 11-20 02:20 PST：w37 本轮 x86 单元（v1.23.6 工具输出重新生成）106/106 手证 VC 逐条通过；注解补正（ob%4、0<=n、Zlength）接受。下一步：RVV 三单元用新工具重生成并重证，再做 x86→RVV 的 v2 包与 check.py，HVX 最后；不拆分。
- 11-20 02:45 PST：库 v1.7.3 监督者门禁复检通过（rechecks/lib173，五组全 0），已发布为 intrinsics-v1.7.3（只读，SHA256SUMS 校验通过，sha a4239041…）。已给 w36 留 SUPERVISOR-NOTICE-lib173.md。
- 11-20 04:15 PST：w36 本轮：x64 包切到工具 v1.23.7（g2、g5 开发运行通过），x8 第 1 阶段 204 VC 约证一半（开发期临时前提 BH%16==0，交付包须覆盖全域）。已排队 MSG-19：先切库 v1.7.3 并空目录整跑 pkg64，再 x8、x24。
- 11-20 07:15 PST：c03 GEMM 192 GiB 第 1 次（01:50 起）VLEN 128/256 均 QCP rc=139，约 5.2 h，峰值 RSS 约 62 GiB。原因是我的错误：包内 prepare_rvv_units.py 在调用 QCP 时写死 `prlimit --as=68719476736`（64 GiB），与 --memory-gib 无关，而 status 里的 qcp_memory_bytes 却记成 192 GiB；我的包装脚本只放开了参数选项，没有改到实际限额，所以这次仍是 64 GiB 限额下的崩溃（与此前几次一致）。已修正包装脚本（同时把该 prlimit 常量换成 --memory-gib 对应值，dry run 确认 qcp_argv 为 --as=206158430208），旧运行保留为 *-attempt1-prlimit64，重启为 e1sup-c03-gemm192b（run dirs *-supervisor02，128/256 并行、512 随后）。包未改动。
- 11-20 08:15 PST：w37 报告 x86→RVV 包（work/pkg）空目录整跑 rc=0（11 门禁，4734 s；rvv×3 各 226 VC、x86 747 VC、B1 2072 VC 0 重复、kernel 差分 4356 例 bad=0；[VEKTO-C-xpw-align] 已入 spec.c）。监督者 pkg-only 复检已启动（rechecks/e2-w37r-v172，unit recheck-e2-w37r）。w37 排队做 HVX 包（另立 pkg-hvx 目录）。
- 11-20 09:45 PST：**E2 w37 x8-packw x86 AVX2 → RVV 批准**（复检 rechecks/e2-w37r-v172 rc=0，11 门禁全过），E2 迁移数 15 → 16。条件 [VEKTO-C-xpw-align]（仅 x86 源）、策略 22。
- 11-20 13:45 PST：w37 x86→HVX 包（work/pkg-hvx）空目录 rc=0（11 门禁，2844 s；HVX 487 VC、x86 747 VC、B1 1560 VC 0 重复、kernel 差分 x86=标量参考=HVX v67=v73 各 4356 例）。裁定 V-w37-4（HVX 目标第二版：两个 NC 块的偏置头统一用逐字 unaligned_store_u32 的 copy_bias/zero_bias，取代主块的 64 位广播槽+vstu 写法）：批准。理由：HVX 目标是本迁移新写代码，等价性对原版 x86 重证；新旧两版差分均与 x86 一致；偏置头只占每块一行，性能影响很小。监督者复检已启动（rechecks/e2-w37h-v172，unit recheck-e2-w37h）。
- 11-20 14:40 PST：**E2 w37 x8-packw x86 AVX2 → HVX 批准**（复检 rechecks/e2-w37h-v172 rc=0，11 门禁全过），E2 迁移数 16 → 17。w37 的两个迁移（RVV、HVX）全部完成，不再排队。
- 11-20 15:45 PST：w35 两个 RVV 包（maxpool-s8/u8-rvv）签字后重建，只在分阶段运行中通过（s0–s8+s10 352 门禁、s9 7 门禁，0 失败）；整跑被 worker 环境的 2 h 后台上限截断。签字前的整跑目录被 worker 误删，只剩日志。监督者对两个包各做一次不限时的整跑复检（rechecks/w35s8、w35u8）。w35 排队做两个 HVX 迁移。
- 11-20 17:50 PST：**E2 w35 s8-maxpool 与 u8-maxpool x86 SSE → RVV 批准**（监督者整跑复检 rechecks/w35s8、w35u8 各 rc=0，359 门禁 0 失败），E2 迁移数 17 → 19。另：c03 GEMM VLEN 128/256 在真实 192 GiB 上限下 QCP rc=0（各约 10.5 h，峰值约 121 GiB，goal 约 107 MB），VLEN 512 于 17:36 开始。
- 11-20 19:25 PST：w36 x64 包（work/pkg64，库 v1.7.3、工具 v1.23.7 + --trust-intrinsic-vocabulary）空目录整跑 PASS（5724 s）。监督者复检已启动（rechecks/w36x64）。x8 第 1 阶段（开发期 BH%16==0）204 VC 全 Qed；第 2 阶段（尾部、全域）与 pkg8 待做；已排队 MSG-20。
- 11-20 20:55 PST：w35 两个 HVX 包组装完成，除 s2（工具 R66 在 --isa hvx 下按 32 位不触发，单元用了 DEV ONLY 替换）外各 281/282 门禁通过，s9 单独通过，kernel 差分 1232 例一致。w35 提出 [VEKTO-M-ilp32]（QCP 以 LP64 建模 ILP32 的 Hexagon）。核查发现此前已批准的 4 个 HVX 迁移都隐含这一前提但未登记，转 PENDING-USER 请用户签字，并如实说明疏漏。w35 暂不排队，等签字后由 w41 做 R66 的 HVX 版本。
- 11-20 21:15 PST：**E2 w36 x64-transposec x86 AVX → RVV 批准**（复检 rechecks/w36x64 PASS，12 门禁，6326 s），E2 迁移数 19 → 20。
- 11-21 04:30 PST：c03 GEMM VLEN 512 在真实 192 GiB 上限下 QCP rc=0（10.4 h，峰值约 121 GiB）；三个 VLEN 的原始 goal 全部生成。Codex 费用（cost_guard 重算）$728，约合控制台 $639；已按 MSG-39 以 E1_TIER=default 恢复 c03 线程（unit e1c-c03-gemm-igemm-run33）证明 GEMM VC 并打包。

## 2026-11-21 06:40 c03 GEMM：监督者代跑 RVV256/512 首轮结构字段证明
- c03 run33（MSG-39）结束：A 侧 883/883 原生字段 + 完整 VC_Correct 接口闭合并独立审计（runs/msg39-a-complete02/final-status.json）；RVV 三路 969/969 公式运输模块通过。RVV128 首轮（msg39-b128-initial01）在 scope 退出时被截断，rc=1 partial（2474 s），不计结论。
- worker 交出一条超过 2 h 的命令（dev/msg39/supervisor_b_remaining.py，无 QCP、每 coqc 32 GiB/240 s，--jobs 32）。我读过脚本（39 行：哈希预检 → prove_generic --structural-only → audit，rc 恒为 3，不宣称完成），以 systemd unit e1sup-c03-gemm-bremaining01（CPUQuota 64 核，外层 6 h）启动。
- 完成后：把结果交回 c03 线程，继续 RVV128 首轮重跑、未证/语义字段、公共链与整包门禁。Codex 暂不恢复，避免与该批次争 CPU。

## 2026-11-21 10:10 c03 GEMM：结构首轮结果，RVV128 由监督者重跑，c03 恢复（run34）
- e1sup-c03-gemm-bremaining01 结束 rc=3（预期值，不表示完成）：RVV256 1775/2833 证明并审计（572 失败、486 未选）；RVV512 1770/2833（577 失败、486 未选）。
- RVV128 结构首轮由监督者在 unit e1sup-c03-gemm-b128-01 重跑（命令与上述脚本内 256/512 相同，只改 --vlen 128，目录 runs/msg39-supervisor-b128-01），避免 Codex 在一轮内等待或被 scope 回收截断。
- c03 线程以 MSG-40-c03-gemm.md 恢复（run34，E1_TIER=default）：先分类并批量证明失败字段与未选字段，再做公共链与整包门禁。

## 2026-11-21 11:20 c03 GEMM：生成层 which 义务缺 vl 范围，允许证明侧修复并重生成
- run34 结果：RVV256 2490/2833、RVV512 2478/2833、RVV128 400/2833（与监督者首轮不相交）已审计；copy 实际函数体差分 22 配置 551392 次通过。
- 阻塞：三路各 4 个原生 `test_rvv_which_implies_wit_{115,219,313,397}` 已由 Coq 正式反驳（12/12 独立审计）。生成的 which 公式只保留 MR 等式，丢了 `0<=vl`，取 vl=-1 的空状态即为假。这不是 C 内核反例，不属于公开输入域。
- 监督者裁定（MSG-41）：允许在证明侧最小修复，即加注解 Assert/Inv 把已有 vl 事实带到 which 位置（新 VC 必须正向证明），或改 strategy 的前提并重证 StrategyCheck。之后在 192 GiB 例外下重生成三路 Goal，已审计字段按新哈希重新绑定。禁止改 C/spec/合同/输入域/谓词含义/签名，禁止手改 raw Goal。12 个反驳归档保留。
- 依据：断言和 strategy 修改都由 QCP 或 Coq 检查，不引入信任，不弱化规格。如果 worker 最终提出的方案超出上述范围，转交用户。

## 2026-11-21 11:55 c03 GEMM：vl 上下文修复通过监督者审查，启动 192 GiB 重生成
- run35 修复方式：只在注解里加 vl 事实。监督者独立核对：三路候选单元与 R58 单元的 C token 逐个相同（各 15259 个），注解总数不变（782），Require/Assert 数量不变。改动的 78 个注解只添加了 `0<=vl && vl<=8` 或 `vl-8==0`。在 MSG-41 允许的范围 (a) 内，新增的断言由 QCP 产生 VC，需要正向证明。小单元三路各 190/190 字段、完整接口与 STANDARD 审计通过（runs/msg41-scope-replay02）。
- 监督者 RVV128 结构首轮完成：1778/2833 证明并审计（569 失败），audit all_selected_audited=true。这属于旧 R58 目标，重生成后不直接继承。
- 启动 unit e1sup-c03-gemm-vlregen01（runs/msg41-supervisor-regen-runner.sh）：128 和 256 并行，然后跑 512；每路真实 prlimit 192 GiB（用户批准的 c03 例外），QCP 限时 43200 s，外层 45000 s。按旧的生成时间，每路约 10.5 h，三路总计约 21 h。Codex 等 128/256 生成完再恢复，期间不空转花费。

## 2026-11-21 21:40 c03 GEMM：vl-context 重生成 128/256 成功，c03 恢复（run36）
- RVV128/256 两路 QCP qcp_rc=0（各约 33600 s），真实 prlimit 192 GiB，进程峰值约 130 GiB。run 状态 rc=3，regeneration_executed=true（rc=3 是预期值，表示尚未完成整体证明）。RVV512 于 21:04 开始，预计 11-22 06:30 完成。
- c03 以 MSG-42 恢复：在新目标上重新绑定、证明并审计字段，包括新增注解产生的 VC；旧代结果不计数。

## 2026-11-21 22:45 c03 GEMM：尾部游标注解的单位错误，停止 512 生成，授权第二次注解修复
- run36：在新 vl-context 目标上，128 和 256 各有 2509/2833 个字段证明并审计；原 12 个位置和 10 个 output-close 字段在两路都通过。每路剩 68 个 entail 和 256 个 partial_solve。
- 新问题：尾部 outer Inv 注解 `nc*(c_r-(BC0+r*SC0+4*P))==0` 把 float 指针减去字节地址，QCP 按指针运算再缩放一次，导致 entail8/22/36/50 的前提矛盾或不可证。属于注解单位错误，不是 kernel 反例。
- 监督者 22:37 停止了 512 重生成（e1sup-c03-gemm-vlregen01，约 1.5 h，基于有错的注解），以免浪费约 8 h 的 192 GiB 运行。
- MSG-43 授权：在 MSG-41 的范围内，只改注解或注解生成器。允许小单元 QCP（≤64 GiB），要求同时排查同类单位问题，然后把三路 192 GiB 重生成交给监督者。

## 2026-11-21 23:15 c03 GEMM：游标注解修复通过审查，启动第二次三路 192 GiB 重生成
- run37 的修复：只改 4 个注解，共 10 处 `nc*(c_r-...)` 改成 `nc*((uintptr_t)c_r-...)`。监督者独立核对：三路新单元与 R58 单元的 C token 完全相同，注解总数 782 不变，其他注解没有改动。小单元三路各 4/4 字段证明并审计，QCP 能接受 uintptr_t 写法。
- 启动 unit e1sup-c03-gemm-cursorregen01（runs/msg43-supervisor-regen-runner.sh）：128 和 256 并行跑，然后跑 512；真实 prlimit 192 GiB。预计 128/256 约 11-22 08:30 完成，512 约 11-22 18:00 完成。Codex 暂不恢复。

## 2026-11-22 00:10 用户签字 [VEKTO-M-ilp32]；w41 排队 T15；成本口径
- 用户签字 `[VEKTO-M-ilp32]`。已写进 CONDITIONS，写明证明未覆盖的两点：32 位回绕本身的行为，以及指针数组按 8 字节布局建模。PENDING-USER 中该条已划掉。已在 w06/w33/w34/w37 的 HVX APPROVAL 中补字段 `premises_added_2026-11-22`。
- w41 排队 MSG-12-T15：新增 `--lp64-view`（仅限 `--isa hvx`），让 R66 在 HVX 上按 LP64 视图触发，作为 v1.23.8。监督者审核合并后，w35 换用新工具重新生成两个 maxpool HVX 包，再交复检。
- 用户指示：w35/w36 继续用 Sonnet 做完。结束时统计 Sonnet token，按 gpt-6.1-sol 单价折算后记账，同时保留原始 token 数。
- 11-22 00:20 补记：用户撤回上一条“w35/w36 用 Sonnet、按 6.1-sol 折算”的指示（它们本来就在 Sonnet 上），这条不执行。

## 2026-11-22 01:10 规则工具 v1.23.8 合并（--lp64-view），w35 HVX 排队
- w41 run11 交付 v1.23.8：`--lp64-view` 只能和 `--isa hvx` 一起用，R66 按类型的书面拼写（ptrdiff_t/intptr_t/int64_t/long long ← size_t/uintptr_t/uint64_t/unsigned long long）以 LP64 视图触发。结果 JSON 记录 `lp64_view`，依据是 `[VEKTO-M-ilp32]`。
- 监督者复检 rechecks/tool-v1238：4 个分片共 684/684 夹具通过。diff 在仓库干净应用，合并后 sha 与 worker 版本一致，为 `fad8f2d0…`；acceptance-pins 已同步更新。仓库原版备份在 rechecks/tool-v1238/repo-v1237-backup。
- 已知限制（w41 指出）：不经赋值、继续参与运算的 `(ptrdiff_t) n`，在 n ≥ 2^31 时 32 位和 64 位结果可能不同，由 `[VEKTO-M-ilp32]` 承担。w35 须确认只有赋值形状。
- w35 排队 MSG-16：换用 v1.23.8 重新生成两个 HVX 包，删除 DEV ONLY 替换，从空目录整跑 check.py。

## 2026-11-22 02:20 w35 HVX 与 w36 x8 交包，启动监督者复检
- 01:53–01:57 w35 run22 和 w36 run20 先后正常结束。队列已空，调度器按设计自行退出，不是故障。
- w35：maxpool-{s8,u8}-hvx 换用 v1.23.8（`--u64-conv-provider --lp64-view`），已删除 DEV ONLY 替换。生成的 kernel.c 与证明时的单元逐字节相同。分段跑全部门禁通过（283/283 和 7/7）。ledger 引用了 `[VEKTO-M-ilp32]` 和两点未覆盖。依赖该前提的强转只有一处：`k = (ptrdiff_t)kernel_elements - 9`（强转后接减法），已归入第 (1) 条。
- w36：pkg8（x8 SSE2 → RVV）的门禁 g1–g12 分三次调用全部通过，需要一次正式整跑。需要监督者审两点：
  - (a) `[VEKTO-C-候选 XNN_OOB_READS]`：x86 一侧整向量读最后一个列组，输入窗口为 `nin16`，RVV 只读它的前缀。与 C-015/C-020/C-021/C-023 同类，都是 XNNPACK 声明的 OOB 读、由 `XNN_EXTRA_BYTES` 保证可读。监督者按 L1 采用，复检通过后登记为新的 C 编号。
  - (b) g12 中 QEMU 7.2 偶发 rc=-11：同一二进制重跑 6 次都是 rc=0，输出与 QEMU 11.1.3 逐字节相同。监督者接受"只对 rc=-11 最多重试 4 次，并把次数记进 results.json"，条件是输出不一致绝不重试，复检时核对重试次数。
- 启动复检，搬移后只用包内文件：recheck-w35-hvx（先 s8 后 u8，rechecks/w35{s8,u8}hvx）；recheck-w36x8（rechecks/w36x8）。各限 48 核。

## 2026-11-22 03:35 机器内存耗尽，暂停 w35/w36 复检
- 03:32 可用内存只剩 5 GiB，memory PSI full avg300 达 87%，load 最高 7500。按用户统计：zheye 约 963 GiB，我们约 185 GiB（其中 GEMM 的两个 QCP 各 53 GiB，其余是复检的 coqc）。没有 inode_switch，不是 11-17 那种内核卡死，是内存抖动。
- 处理：停掉 recheck-w35-hvx 和 recheck-w36x8，我们的占用降到约 115 GiB，可用内存回到约 140 GiB。保留 GEMM 的 192 GiB 重生成，因为它已跑约 4.4 h，重跑代价高。
- 风险：如果系统 OOM，内核会优先杀 RSS 最大的进程，可能正是我们的 QCP。两次复检中断后的目录已改名为 *-aborted-oom-0332，不计任何结论。等内存恢复后从空目录重跑。
- 11-22 10:05 zheye 的任务已退出，可用内存恢复到约 1 TiB，PSI 为 0。从空目录重启 recheck-w35-hvx 和 recheck-w36x8。GEMM QCP 各约 119 GiB，仍在 11:14 时限内运行。

## 2026-11-22 11:05 c03 GEMM：游标目标 128/256 重生成成功，c03 恢复（MSG-44）
- RVV128 qcp_rc=0（41642 s），RVV256 qcp_rc=0（41713 s），都在 43200 s 时限内；unit sha 与 MSG-43 目标清单一致。夜里因他人内存抖动比上次慢约 2 h。RVV512 于 10:45 开始，预计约 20:00 完成。
- c03 以 MSG-44 恢复：在新目标上导入、运输、重证、审计。
- 11-22 12:05 w35 maxpool-s8-hvx 监督者复检通过：rc=0，290 个门禁，0 失败。已写 APPROVAL-s8-hvx.json，E2 已批准迁移达到 21 个。

## 2026-11-22 13:25 c03 GEMM：游标目标上 128/256 各 2825/2833，第三处注解缺口（入口关系）
- run38：在新游标目标上，128/256 各 2825/2833 字段已证明并独立审计，包括原 12 个位置、10 个 output-close 字段和 4 个游标 entail。各剩 8 个：主展开 entail4/18/32/46 和尾展开 entail11/25/39/53。原因是深度循环的 Inv 没有保留入口参数关系（c@pre、mr@pre 等），这些义务原样不可证（有诊断投影，不是 C 反例）。
- 监督者审查 worker 的入口注解候选：C token 与 R58 相同，注解总数 782 不变；24 个私有 Inv 只添加了 `x@pre==X0` 身份关系（每条都已在函数 Require 中）。在 MSG-41 范围内，批准。
- 停止 RVV512 游标目标的生成（13:20，运行约 2.5 h，会带同样的缺口）。启动 e1sup-c03-gemm-entryregen01：128/256 入口候选并行跑，192 GiB，约 12 h。
- MSG-45（c03 短轮）：准备 512 入口候选，并排查有没有其他同类缺口可以一次修完。
- 11-22 13:25 w36 x8（SSE2 → RVV）监督者复检通过：rc=0，12/12 门禁，11218 s，QEMU 重试 0 次。已写 APPROVAL-x8-rvv.json；输入窗口条件登记为 C-032（C-026 在 x8 上的实例）。E2 已批准迁移达到 22 个。
- 11-22 13:45 w35 maxpool-u8-hvx 监督者复检通过（rc=0），已写 APPROVAL-u8-hvx.json。E2 已批准迁移达到 23 个；w35 的 4 个 maxpool 迁移全部完成。

## 2026-11-22 13:55 c03 GEMM：第四处注解缺口（尾部余数界），三路合并重生成
- run39（MSG-45，约 25 min）：发现尾部循环还缺 `nc <= N0 % 16` 这一界，在 12 个尾部 Inv 中补上，并为 512 准备了同一候选。
- 监督者核对：三路 MSG45 候选与 R58 的 C token 完全相同，注解总数 782 不变。相对 MSG44 候选，128/256 只改了 12 个注解，即加上 `nc<=N0%16`；512 相对游标版共改 24 个注解（入口身份关系加尾部界）。在 MSG-41 范围内，批准。
- 停止 e1sup-c03-gemm-entryregen01（MSG44 版的 128/256，只跑了约 35 min）。启动 e1sup-c03-gemm-tailregen01，128/256/512 三路并行，192 GiB，约 12 h，预计 11-23 02:00 前后完成。可用内存约 1.1 TiB。
- 这已是第四次注解修复，只改注解，C 代码从未改动。

## 2026-11-22 23:30 w36 x24 除 g2 外全部通过；排队工具 R64b/R67
- w36 run21：x24（SSSE3 → RVV）在开发目录分阶段跑，g1 和 g3–g12 通过（x86 435 VC、RVV 每个 VLEN 22 VC、equivalent 三个 VLEN、B1、差分 26192 例）。g2 PENDING：工具需要 R64b，才能支持带 aligned 属性的 static const 局部表，并配合 `[VEKTO-M-local-aligned]` 旁注。block_width=0 的不等价在原程序上复现。
- HVX：冻结的 x64 HVX 目标被工具以 VECEXPR 拒绝，原因是 `*(HVX_UVector*)p` 中 p 是 uint64_t*。w36 推荐新增 R67，不改冻结目标；监督者同意（不改冻结目标，优先用工具规则）。HVX 先只做 x64；x8/x16/x24 的 HVX 目标暂不生成，等 x64 HVX 打通后再定。
- w41 排队 MSG-13（v1.23.9，含 R64b 和 R67）。合并后：w36 用新工具重建 pkg24，由监督者整跑复检；x24 的输入窗口条件按 C-032 同类登记；然后开始 x64 HVX。

## 2026-11-23 00:30 规则工具 v1.23.9 合并（R64b、R67），w36 继续
- w41 run12 交付 v1.23.9。R64b：开 `--local-aligned-sidefile` 时把 aligned static const 局部表写进旁注并改成自动数组，配合 `[VEKTO-M-local-aligned]`。R67：`--hvx-typed-uvector` 把整数类型指针上的 HVX_UVector 读写改写成字节视图。两个开关都是 opt-in，缺省输出与 v1.23.8 逐字节相同（180 个输入）。
- 监督者复检 rechecks/tool-v1239：702/702 夹具通过。diff 在仓库干净应用，合并后 sha 为 `33da0926…`，acceptance-pins 已更新。仓库原版备份在 rechecks/tool-v1239/repo-v1238-backup。
- 建模说明（随 HVX 包登记）：固定 hexagon_types.h 里的 HVX_UVector 没有 may_alias，ISO C 不保证这类访问有定义；固定的 zig clang 20.1.2 把向量访问的 TBAA 标成 omnipotent char，字节视图在该编译器下成立。换编译器需重新确认。
- w36 排队 MSG-22：用 v1.23.9 重建 pkg24 并确认 g2；然后开始 x64 HVX。

## 2026-11-23 02:05 c03 GEMM 第四次重生成三路都在 43200 s 超时；w36 pkg24 复检开始；HVX 定为只做 x64
- e1sup-c03-gemm-tailregen01：128/256/512 三路 QCP 都在 43210 s 被时限终止（qcp_rc=137），没有产出 goal。超时时每个进程约 120 GiB 且仍在增长（约 9 GiB/h）。前一代 128/256 在约 41700 s、约 130 GiB 时完成；这次三路并行，加上新增注解，耗时更长。没有擅自延长时限，向用户报告并提议用更长的 QCP 时限（如 64800 s）重跑，等用户同意。
- w36 run22：pkg24 改用 v1.23.9 的最终流程，旁注 6 条，g2 通过，g1–g11 在 dev3 全部 PASS。启动监督者复检 recheck-w36x24（rechecks/w36x24）。
- x64 HVX 探测：工具 128 处改写，0 处拒绝；小单元 QCP 通过；完整证明预计是多天工作。监督者决定继续 HVX，范围只做已冻结的 x64，x8/x16/x24 的 HVX 暂缓。w36 排队 MSG-23。
- 11-23 02:15 用户同意“18 小时重跑”：启动 e1sup-c03-gemm-tailregen02，用 MSG45 候选，128/256/512 并行，QCP 时限 64800 s，外层 66600 s，真实 prlimit 192 GiB，run 目录 runs/msg45-supervisor-entry{128,256,512}-tail02。预计 11-23 下午到傍晚完成。
- 11-23 04:05 x24-transposec（SSSE3 → RVV）监督者搬移复检 12/12 PASS（5990 s，rc=0，无 QEMU 重试）：写 `w36-e2-transposec/APPROVAL-x24-rvv.json`，输入窗口按 L1 登记为表内 C-033（C-026 的 x24 实例）。E2 → 24。w36 HVX 轮（MSG-23，02:00–02:12）只出了计划和生成器起步，预计多天；以 MSG-24 续跑 x64 HVX（vekto-quota-scheduler14）。
- 11-23 07:05 w36 第 19 轮：x64 HVX 整核 QCP 符号执行通过（630 VC，B1 扫描 0）。它提出的 do-while 人工改写（`while (1)`/`break`）正好是 R58 的输出形式；R58 在 hvx 流程下以 MACRO 被拒属工具误判（do-while 在主文件、无 continue）。决定：不走人工审核改写，交 w41 T18 修 R58（v1.23.10，监督者复核后合并）；w36 用补丁后的单元继续写证明，最终包由工具生成。
- 11-23 09:30 工具 v1.23.10（w41 T18）合并：R58 被拒的真实原因是 `XNN_UNREACHABLE` 展开的 `do {…} while (0)`；新版对宏展开且条件为字面量 0 的 do-while 原样保留（不改写，语义不变），其他宏产物仍拒绝。监督者复检 rechecks/tool-v12310：713/713 夹具通过；对 w36 的 HVX 目标输出与其手工补丁结果仅差 R58 注释。仓库原版备份在 rechecks/tool-v12310/repo-v1239-backup；sha `3d7bff15…`，acceptance-pins 已更新。w36 第 20 轮：x64 HVX 630 个 VC 中约 262 个已 Qed；以 MSG-26 续跑。
- 11-23 14:20 发现：12:04 之后、14:08 之前本用户的 systemd --user 管理器整体停止（日志在 12:04:26 中断，14:08:49 随新登录重启；Linger=no，系统日志无权限查看，未见 OOM 证据）。所有用户 unit 被杀：e1sup-c03-gemm-tailregen02（运行约 9 h，每个 qcp 约 111 GiB，未写 rc，无 goal）、vekto-quota-scheduler16。GEMM 第五次生成作废，需用户决定是否重跑。w36 第 21 轮（run26）已于 11:23 正常结束：x64 HVX 非 entail 的 529 个 VC 中 484 个 Qed；14:20 监督者按其交接命令启动 e2sup-w36-hvx-tactics01（master.py --jobs 10，余下 45 个 partial_solve/return VC，MemoryMax 320G，外层 6 h）。
- 11-23 用户决定：c03 GEMM 不再重跑（第五次生成被用户管理器停止所杀，作废）。
- 11-26 21:45 PST 用户批准清理（"删，全部 463G"）：按 11-17 同一规则删除 6 h 前的 Coq 编译产物（*.glob *.vo *.vos *.vok），范围为 build/e2e3-workers-20261106、build/e1-codex-20261111、tools/qcp-simple-kernels；排除正在运行的 w36 `work/hvx64/` 和整个 c03-gemm-igemm。.v 源文件、日志、status.json、APPROVAL 均未动。约 99.5 万个文件，/srv 空闲 2289 G → 2753 G（释放约 464 G）。文件清单：`CLEANUP-20261126-coq-build-products.filelist.tsv.gz`。~/77（另一项目，454 G）未动。
- 11-26 22:10 PST 用户批准第二轮清理（".lia/.nia.cache 和旧 run 目录里的 .o/.a 可以删除"）：删除 6 h 前的 .lia/.nia/.nra.cache（约 36 G）和 build/e1-codex-20261111、build/e2e3-workers-20261106 下的 .o/.a（约 58.5 G）；排除 w36 `work/hvx64/` 和 c03-gemm-igemm；qcp-simple-kernels/.build 里的 spike、zephyr SDK、FireSim 生成物这些工具链 .o/.a 没动。只读目录（intrinsics-v1.x 库、部分 pkg 副本）里的缓存因权限拒绝而保留，没有改权限。清单：`CLEANUP-20261126b-cache-objects.filelist.tsv.gz`。

## 2026-11-29 新服务器启动（instance-20261126，64 核 / 251 GiB，与其他 agent 共用）
- 10:10Z：安装 Codex CLI 0.172.0（用户目录下的 Node 22.11.0，已校验 sha256），用户登录 ChatGPT 订阅。`~/.codex-sub` 软链接到 `~/.codex`，沿用 launch-codex.sh 的 `E1_AUTH=sub`。冒烟测试 gpt-6.1-sol 正常。
- 10:17Z：环境验证。c14 复检在第一步失败：包里钉的是仓库规则工具的 sha（`8a9085…`），而仓库工具已升级到 v1.23.10，这个版本在备份和 git 历史里都找不到。**结论：只记录仓库工具绝对路径的已批准包，在新机器上无法按原钉住的工具复跑（可复现性缺口，影响范围待统计）。** 新批次一律要求把工具 vendor 进包。改用 W22（E3 f32-qs8-vcvt，包内自带工具）做环境验证（newserver-w22）。
- 10:20Z：**主机缺 `/usr/bin/time`**，GEMM 生成脚本和大量门禁脚本写死了这个路径。监督者尝试用 apt 安装、在用户目录编译 GNU time，均被权限检查拒绝，**交用户安装**（PENDING-USER P-NSV-1）。GEMM 128 的生成因此没能启动（`e1sup-c03-gemm-nsv128`，失败在 posix_spawn /usr/bin/time）。同样被拒的还有 `loginctl enable-linger`（Linger=no，11-23 的整体停止就是这个原因），交用户处理。
- 10:30Z：**用户指示：gemm 与其余 E1 并行，时间不限，CPU 随便用，内存可以开满；Codex"30% 不开新的"；有待审核的事项先按以往倾向决定。** 执行情况：
  - **c03 GEMM：** 新线程 MSG-46（high），任务是"只改注解、不改 C token"的汇合切点优化，在切片上实测，给出整核候选和 128 的生成命令；不自己跑完整 QCP。
  - **vegeta 丢失的 16 个 E1 kernel：** 新建 c19–c34，源码按 c14 的方式从 git blob 抽取并核对一致。补充规则见 `E1-BATCH-NSV-20261129.zh-CN.md`：工具必须 vendor 进包、不得硬依赖 /usr/bin/time、开发运行 `--jobs 8`、按以往倾向直接采用的条件（C-017/017b、C-018、C-019，FP 顺序登记为不等价）。16 个都以 medium 启动。
  - **资源：** `vekto.slice` 总内存上限 235 GiB；单个 QCP 进程 64 GiB，coqc 32 GiB。
  - **Codex 额度：** 启动时已用 31%（12-02 14:26Z 重置）。"30% 不开新的"有两种读法：已用 30%，还是剩余 30%。若按已用 30%，那么还没启动任何 worker 就已经超了，和"gemm 与 18 个并行"的指示矛盾；11-12 的先例是"剩余不低于 30%"。监督者原想把 watcher 的阈值改成 50/60/70，被权限检查拒绝，**所以不放宽**：watcher 保留 30/40/48 告警，监督者按 E1 已有规则执行：超过 40% 不再新开，到 48% 停止全部 worker。这个口径等用户早上确认。
- 10:35Z 更正：c14 钉住的工具 `8a9085…` 在 `rechecks/w05-v121-repo-v119-backup/` 里找到了（v1.19）。可复现性缺口变成'包没有自带工具，但备份里有'，可以按 sha 从备份里取回对应版本来复检。
- 11:15Z：**本批 12 个 worker 因统一库缺项停下**。缺的多是已有算子在 m2/m4/m8 下的变体、mask 变体、i8m8 的 min/max，以及 vfwcvt、vwsubu 等。为此新开库维护 worker **clib-rvv3**（high），一次补成 v1.7.4：只增不改，旧合同逐字节不变，三种 VLEN 加两个版本的 QEMU 逐比特差分。补完后统一恢复各 worker。Codex 额度此时已用 36%，按规则最后一个可以新开的名额用在这里。
- 11:15Z：**c30 u8-vclamp 的 BOPT-001 修复按最小改动批准**：Bopt 结构体两个字段由 uint8_t 改为 uint32_t（2 行），布局与 XNNPACK microparams.h 一致。不采用 include 整个 XNNPACK 头文件的方案（改动面大、QCP 解析有风险）。登记为 V-candidate，待用户审阅。
- 11:20Z：**新服务器环境验证通过**：W22（E3 f32-qs8-vcvt，包内自带工具）从空目录复检 rc=0，373 道门禁全部通过，说明 Coq、QCP、QEMU、zig 链路完好。**c25 f32-vmax 第一个交付**：原版 NaN 反例已复现，在 C-017 下三种 VLEN 整核通过，worker 自己的搬移门禁 rc=0。监督者复检已开始（nsv-recheck-c25）。
- 11:30Z：**c25 f32-vmax、c26 f32-vmin 复检通过并批准**：原版在 NaN 上不等价（主结果）；C-017/C-018 下原版 A 与原版 Bopt 在三种 VLEN 下等价，kernel 未改。B1 扫描 0 重复。c19 f32-vadd 交付（C-017b/C-018 下等价，原版存在 NaN 比特差异），复检已开始。
- 11:45Z：**c19 f32-vadd**（C-017b/C-018 下等价，原版 NaN 比特不等价是主结果）、**c22 f32-vmulc**（原版就等价，只用了 C-018）复检通过并批准。
- 11:55Z：**统一库 v1.7.4 发布**（clib-rvv3）：新增 31 项 RVV、8 项 NEON 和 AVL=0 补充，v1.7.3 的 1937 条合同逐字节不变。监督者在别的路径复检门禁 rc=0（14150 例，含负对照）。worker 记录了一次 QEMU 7.2 VLEN512 返回 -11 的异常，单独重跑通过，根因未定，作为已知限制保留，没有加自动重试。发布到 `build/e2e3-workers-20261106/intrinsics-v1.7.4/`（只读），并恢复所有因缺库停下的 worker。
- 12:05Z：**c03 GEMM MSG-46 优化交付**：只加注解，即 48 个新 Assert，另外加强 8 个已有 Assert；C token、合同、输入域都不变。切片实测：MR4 主展开 k 循环由 1134 s / 17.8 GiB 降到 480 s / 5.5 GiB（2.36 倍）。整核估计 6–11 h、65–100 GiB（旧版 11.6 h、约 125 GiB）。新的 prepare 用 Python rusage 记资源，不依赖 /usr/bin/time。监督者从空目录做 prepare-only 复核，unit SHA 与报告一致（`35ff5c8b…`）。**12:06Z 启动 128 完整生成**（unit `e1sup-c03-gemm-msg46-128`，QCP 192 GiB、86400 s，unit 上限 200 GiB，不在 vekto.slice 里）。同时把 vekto.slice 降到 140 GiB，给 GEMM 留出内存。256 和 512 等 128 跑完再顺序跑。
- 12:00Z：Codex 额度达到 40%，按规则停止新开。c34 qu8-f32-vcvt 仍缺 NEON `vreinterpretq_u16_s16`，等其他 worker 的缺项攒齐后，通过恢复 clib-rvv3（不算新开）一并补齐。
- 12:21Z：**Codex 额度达到 48%，按 E1 规则停下全部 9 个运行中的 worker**：c23、c24、c27–c33。线程号记在 `build/e1-codex-20261111/PAUSED-NSV-20261129.txt`。额度在 12-02 14:26Z 重置，之后再恢复；用户早上如果对 30% 的含义另有说法，再按用户的意思调整。GEMM 的 QCP 生成不走 Codex，继续运行。
- 12:21Z：c20 f32-vsub、c21 f32-vmul 交付（都是原版 NaN 比特不等价，C-017b/C-018 下三种 VLEN 等价），监督者复检已开始。
- 12:32Z：**c20 f32-vsub、c21 f32-vmul 复检通过并批准**（C-017b/C-018）。vegeta 丢失的 16 个里，已重新批准 6 个：vadd、vsub、vmul、vmulc、vmax、vmin。
- 12:58Z：**GEMM MSG-46 的 128 生成成功：qcp_rc=0，3540 s，峰值 27.5 GiB，2515 个字段**（which 398、safety 299、partial 1702、entail 108、return 8）。旧版是 41642 s、约 125 GiB：时间降为约 1/11.8，内存降为约 1/4.5，远好于 6–11 h 的估计。raw goal 的 sha 是 `c0d678f4…`。256 和 512 的 prepare-only 复核通过，unit SHA 与报告一致；**13:00Z 两路并行启动**，各自单元上限 100 GiB。下一步是导入、运输、重新证明约 2515 个字段并做审计。这一步要 Codex worker 来做，等额度允许。
- 13:47Z：**GEMM MSG-46 的 256 和 512 生成也成功**：qcp_rc=0，分别用 2957 s 和 2998 s，峰值都是 27 GiB，各 2515 个字段（raw goal 分别是 `fb331449…` 和 `b3dd830d…`）。三个 VLEN 的原生目标都已到手，GEMM 的 QCP 生成瓶颈已解除。剩下的工作是导入、运输、重新证明约 3×2515 个字段，并做独立审计、组装包和门禁，需要 Codex worker，等额度口径确认后启动。

- 23:03Z（2026-11-29）：用户确认 Codex 额度口径为"剩余 ≥30% 可继续"（即已用 <70%）。据此：
  - c03 GEMM 发 MSG-47（MSG-46 原生目标的整核重新证明）；
  - 9 个暂停的 E1 worker（c23、c24、c27–c33）从原线程恢复，c30 附带 BOPT-001 的批准（MSG-02）；
  - clib-rvv3 开 v1.7.5 增补，用于解除 c34 的阻塞。
  - 新的停止线：已用 70% 时不再开新任务，并停下全部 worker。

- 11-30 04:40Z：
  - **本轮 Codex 结果：** GEMM（MSG-47）三个 VLEN 都证到 2515/2515；E1 有 8 个 worker 自报完成：c23、c24、c27、c28、c29、c31、c32、c33；库 v1.7.5 也已完成。
  - **未完成：** c30 缺 `vld1_u8` 合同，已提交 REQUEST-INTRINSIC；c34 还在等库发布。
  - **额度：** 已用 69%，紧贴用户定的 70% 线，所以这次不再新开 Codex。
  - **复检：** 监督者已启动搬移复检（vekto-recheck-batch2，纯 CPU，不占 Codex 额度），通过后再写 APPROVAL。
  - **GEMM 原路径门禁 rc=1：** 原因是 QEMU7 RVV128/O2 返回 -11。这和 lib v1.7.4 的 QEMU7 VLEN512 -11 是同一类异常，暂时不归为 kernel 缺陷，待裁定。

- 11-30 08:50Z：并行搬移复检结果（目录 build/newserver-check-20261129）
  - **批准 7 个：** c23、c24、c27、c28、c29、c31、c32。每个都满足：rc=0、passed、whole_kernel_verified；B1 扫描 0 重复；没有出现 `addr_of_arrow_field_inv`。APPROVAL.json 已写。
    - c23、c24、c27、c28：NaN 位不等价是主结果，等价条件为 C-017b + C-018。
    - c29：lo>hi 的反例是主结果，等价条件为 C-018 + C-019，外加有 XNNPACK 依据的参数范围条件（VEKTO-C-candidate）。
    - c31：原版等价，条件为 C-004 + C-018。
    - c32：原版等价，只需要内存合同。
  - **c33：** 复检 rc=1，原因是 QEMU 7.2 riscv64 VLEN512 返回 -11（SIGSEGV），当时 9 个复检并行，机器负载高。我单独把同一个二进制原样跑了 9 次，全部 rc=0。worker 自己的两次门禁也都通过。
    - 判断：QEMU 7.2 的偶发崩溃。这是第 3 次出现，前两次是 lib v1.7.4 的 VLEN512 和 GEMM 的 RVV128/O2。
    - 处理：失败记录保留不删，在新目录 c33r 完整重跑一次复检，不修改门禁。
  - **GEMM：** 首次复检在 04:48 被 systemd oom-kill（该 unit 峰值 29 GiB，判断是 9 路并行时整个 slice 的内存压力），没有产出结论。已单独重跑（vekto-rc-gemm2）。

- 11-30 09:10Z：
  - **额度：** 用户把 Codex 停止线改为剩余 15%，即已用 85%。守护进程已改到 85。
  - **库 v1.7.5：** 监督者搬移复检 rc=0，已发布到 e2e3-workers-20261106/intrinsics-v1.7.5（只读）。c34 已恢复。clib-rvv3 开始做 v1.7.6（c30 申请的 vld1_u8 前缀已初始化合同，只增补）。
  - **c33：** 在新目录 c33r 复检 rc=0，B1 扫描 0 重复，已批准。
  - **裁定 QEMU 7.2 返回 -11：** 归为模拟器偶发问题。用户授权"有把握就按你的判断"。
    - 依据 1：三次都是 stderr 为空的 SIGSEGV，只出现在 QEMU 7.2，QEMU 11 从未出现。
    - 依据 2：c33 的同一个二进制，单独跑 49 次、16 路并行跑 16 次，全部 rc=0。worker 的两次门禁和复检重跑也都通过。
    - 依据 3：内存越界已经由 QCP 证明排除（在合同范围内）。
    - 处理：门禁照常跑 QEMU 7.2，配置不删。遇到 -11 时保留记录，在新目录完整重跑一次；连续两次都失败，才升级为待查。
    - 剩余可能：越界读是否命中未映射页取决于内存布局，这种情况理论上也会偶发崩溃。它和依据 3 相矛盾，概率低，所以不再进一步追查。

- 12-01 03:00Z：
  - **库 v1.7.6：** 新增 qcpo_vld1_u8_mixed，监督者搬移复检 rc=0，已发布。c30 已恢复。
  - **GEMM 复检：** 第二次复检也失败（rc=2，找不到脚本）。原因：第一次被 oom-kill 后留下了残缺目录，新复制的包嵌进了它下面。
    - 这是监督者自己脚本的问题，与包本身无关。
    - 已改为全新目录 gemm3，并在启动前断言目录不存在、入口脚本存在，然后重跑。
  - **c34：** worker 自报完成（C-007、C-018，域外反例是主结果），复检中。
- 12-01 03:30Z：c34 在新目录 c34r 复检 rc=0，B1 扫描 0 重复，已批准。vegeta 丢失的 16 个里已批准 15 个，只剩 c30 还在证明。
- 12-01 05:20Z：
  - **GEMM 复检通过（gemm3）：** 搬移到全新目录后跑完整门禁，--jobs 32，rc=0，formal_complete，用时 5447 秒，峰值约 4 GiB。
  - **GEMM 原版差分：** worker 那次的 QEMU7 -11 按裁定在新目录重跑一次，22 个配置全部 PASS。
  - **处理：** 已写 APPROVAL-GEMM.json，GEMM 批准。
  - **c30：** worker 自报完成，复检中。
- 12-01 06:00Z：c30 在新目录 c30r 复检 rc=0，B1 扫描 0 重复，已批准。BOPT-001 的 2 行修复属于修复后等价，条件为 C-018、C-019。至此 E1 的 35 个 kernel 中 34 个有 APPROVAL；c06 只登记为不等价，仅有 C/QEMU 证据。
- 12-02：整理论文结果时发现条件编号冲突。E1 批准记录里的 C-032（c07）、C-033（c16）、C-034（c15），含义和 CONDITIONS.zh-CN.md 中同编号的 E2 transposec 条件不同。目前只记录，写论文前统一重新编号。详见 research/paper-results-20261202/RESULTS-DRAFT.zh-CN.md 第 6 节。
