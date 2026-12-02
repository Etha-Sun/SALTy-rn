# 等用户决定的事项（监督者自主运行期间累积，用户回来时一次看）

> 用户 2026-11-07 授权监督者自主运行：盯 worker、复检审批、自行启动新 worker。以下几类仍必须等用户：新增 `Axiom`；人工审核补丁的签字；对外报告；削弱规格或缩小论文声明的选择。监督者遇到时记在这里，不阻塞其他工作。

| 记入时间（UTC） | 事项 | 背景 | 监督者建议 | 状态 |
|---|---|---|---|---|
| 11-07 08:27 | 条件 C-008（f32-ibilinear 输入窗口在同一数组内） | ibilinear 的四个行指针可以别名或重叠，分离逻辑没法直接表达"任意四个指针"。XNNPACK 的 resize-bilinear 算子实际只传 `input + 偏移`（`src/indirection.c`），所以条件是"所有窗口都在同一个只读输入数组内"，窗口之间允许重叠 | 采用。它覆盖 XNNPACK 实际调用路径；没有覆盖的是 ukernel 层由多个互不相关的分配拼成的指针，论文里注明 | **用户 11-07 确认**：设计上的妥协（建模限定，无反例），采用 |
| 11-07 08:46 | 条件 C-009（f32-velu：beta 有限且非零） | beta 为 0、±Inf 或 NaN 时，x86 和 RISC-V 生成的 NaN 符号不同，ELU 按符号选分支，结果不同。XNNPACK 恒设 beta = 1.0f，这些输入经 XNNPACK 不可达 | 采用；原始"不等价"结论作为发现保留 | **用户 11-07 确认**：按 L1 解决（XNNPACK 不可达），采用；原始 A≠B 保留 |
| 11-07 09:55 | 每周额度的节奏 | 7–8 个 worker 并行时每周额度约每小时涨 5%，按此速度约今晚 23:00 UTC 用完（重置在 11-09 02:00 UTC）。监督者已定：70% 后不再新开，85% 后不再恢复 | 维持此规则 | 用户 11-07 确认"可以"；**11-07 晚用户取消限额考虑**（"现在不需要考虑限额了"） |
| 11-08 06:20 | **P-NaN：XNNPACK 的 NaN 行为在 E3 里怎么定性、怎么计数** | W19/W14/W21 的 E3 反例都只出现在 NaN 输入上。W23 排查（`build/e2e3-workers-20261106/w23-nan-clamp-siblings/work/REPORT.md` §6）发现：XNNPACK **没有书面 NaN 契约**；随机测试把 NaN 冲成 0，NaN 断言因此从不生效；只有 vtanh、vrsqrt 在 `special_values` 里断言 NaN→NaN；算子层不过滤 NaN 数据。同一个算子在不同 ISA 上的 NaN 行为不一致，涉及 vexp（XNN-005）、vlog（XNN-006）、x86/scalar 归约（XNN-007）、gemm/dwconv 的 sse/scalar minmax（XNN-008）。四条都已按候选登记，未对外报告 | 建议：(1) 原版 A≢B 和反例始终作为主结果；(2) 定性写成"XNNPACK 未规定 NaN 行为，同一算子跨 ISA 不一致"，不写"违反契约"，算作一类发现，而不是 4 个 bug；vlog 的 NaN/+Inf→88.78 可以单列为更强的候选；(3) 条件结果两条路都保留：有简单修复的（vexp 换位）证 A ≡ B_fixed；没有简单修复的（rmax 归约）证"输入无 NaN"条件下的等价，并在论文里写明这是缩小了的结论。是否采纳"输入无 NaN"作为条件、bug 怎么计数，等你定 | 待定。在此之前 worker 照常做，条件一律标 `[VEKTO-C-候选]`，不计入已批准结果 |
| 11-08 07:20 | P-NaN 补充证据 | W22（E3-23 f32-qs8-vcvt NEON↔RVV）：在 XNNPACK 实际可达的参数下，2^32 穷举只在 NaN 输入上有差异（NEON 把 NaN 量化成 zero point，RVV 量化成 −128），非 NaN 差异为 0。该包的条件结果同样取决于 P-NaN | 同 P-NaN | 待定 |
| 11-08 09:45 | **P-alias：逐元素二元 kernel 的"输入输出不相交"条件** | W25（E3-26 qs8-vadd NEON↔AVX2）的规格要求 input_a、input_b、output 两两不相交。两个 kernel 都没有加 `restrict`，而 XNNPACK 的逐元素算子可能原地执行，也就是 output 和某个输入共用缓冲区。C-014 有 `restrict` 作依据，这一条没有，所以它和 C-008 一样，属于分离逻辑建模上的限制 | 建议：先按"设计妥协"处理，和你对 C-008 的处理一致，论文里写明结论不覆盖原地执行；同时让 worker 评估原地执行能否表达、要多少工作量，再决定要不要补证 | 待定 |
| 11-08 11:30 | **P-axiom：把 QCP 的 Axiom `SeparationLogic.Snaive_C_Rules64.addr_of_arrow_field` 加入 STANDARD 白名单** | W09（E2 f32-velu）桥接层有 6 个 wrapper 义务要用它。陈述是 `&(L.x)` 与 `&((&L)->x)` 在 `rvalue_expr_equiv` 下相等（`CNotation.v:553`），与已经批准的 `LE_arrow_field_congr`、`RE_addr_of_congr`、`eval_addr` 属于同一族 C 语义公理 | 建议批准：这是 C 标准里成立的地址等式；而且在已记录的一致性模型下（`rvalue_expr_equiv := fun _ _ => True`）它显然成立，不会引入矛盾 | 待定 |
| 11-09 02:40 | **已决定：P-NaN** | 用户：同意建议，算作一类错误；有简单修复的就修复 | 执行：XNN-005..008 合并为一类（XNN-005 族），vlog 单列为更强的子项；有简单修复的证 A ≡ B_fixed；没有简单修复的用 C-017（输入无 NaN），论文里写明结论缩小 | **已决定** |
| 11-09 02:40 | **已决定：P-axiom** | 用户批准 `addr_of_arrow_field` | 已加进 `assumptions-allowlist.STANDARD.txt` | **已决定** |
| 11-09 02:40 | P-alias：已向用户说明 restrict 的情况，等用户回复 | XNNPACK 有意不加 restrict：二元和一元 kernel 的测试器都显式测原地执行（`inplace_a/inplace_b`、`TestInPlace`），qs8-vadd 的测试注册了这三种原地用例。QCP 能解析 `restrict` 但不建模，有没有 `restrict`，生成的 goal 完全一样；不相交来自规格里的分离合取，原地执行可以另写一个 output == input_a 的规格单独证 | 见上 | 待定 |
| 11-09 03:00 | **已决定：P-alias** | 用户：可以列为限制，暂不额外证明原地调用 | 登记为 C-018，适用于所有测过原地调用的逐元素 kernel，包括已批准的 vsigmoid、vsqrt、vlrelu | **已决定** |
| 11-09 04:15 | **P-axiom2：新 Axiom `Hsz : sizeof("__m256i") = 32`** | W12（E3-34 s8/u8-vclamp NEON↔AVX2）的 AVX2 kernel 里有 `(const __m256i*)p + k` 这种指针运算，指针按元素大小缩放，需要知道 `__m256i` 的大小。QCP 把 struct 大小建模成 Parameter `sizeof_struct_type`，没有给具体值；Hsz 把它定为 32。这个值是 x86-64 SysV ABI 和 Intel intrinsic 头文件规定的事实 | 建议批准：已批准的公理里没有别的约束 `sizeof_struct_type`，所以给它取一个具体值不会和已有公理矛盾；它是平台的环境前提，在 ledger 里作为 x86-64 ABI 前提写明。不批准也可以：让规则工具加一条规则，把这种指针运算改写成字节指针运算，就不需要 Hsz，代价是 W05 多做一条规则，W12 重做 AVX 一侧 | 待定 |
| 11-09 05:00 | P-axiom2 补充：已有机器证明 | `rechecks/axiom-consistency/Consistency.v` 的 `model_exists` 编译通过：白名单里的全部 QCP 公理加上 Hsz 有一个模型，所以它们不矛盾。附带发现 QCP-B2：QCP 自带但不在白名单里的 `addr_of_arrow_field_inv` 能推出 False（`Inconsistency.v`），本项目没有任何包用到它，白名单已把它标为禁用 | 建议批准 Hsz | 待定 |
| 11-09 05:10 | **已决定：P-axiom2** | 用户批准 Hsz | 已加入 STANDARD 白名单；E3-34 批准 | **已决定** |

## P-W26（2026-11-09 18:35Z，待 W26 写好补丁、监督者预审后再请你签字）：E3 transposec 的两件事
1. **人工兼容改写 `bh = bh;`（✅ 用户 2026-11-09 20:40Z 签字批准："批准"；监督者 18:40Z 预审通过）：** 补丁只改规则工具输出的两个单元（NEON 和 SSE），各在行循环 `}` 与 `if (bh != 0) {` 之间插入一行：
   ```diff
        }
   +    bh = bh;
        if (bh != 0) {
   ```
   - **为什么需要：** 不加这一行时 QCP 2.1.4 会段错误（rc=139），加上就能跑通。这和 W08 的 do-while 崩溃是同一类问题。
   - **为什么等价：** `bh` 是普通 `size_t` 局部变量，不是 volatile，没有被取地址，自赋值不改变任何值或控制流。差分测试也一致：在原版副本里插入同一行后，SSE 原生和 NEON QEMU 各跑 56414 例，断言开和关两种构建下输出都逐字节相同。
   - **约束：** `impl/` 里的原版不动，`check.py` 会从工具输出重新生成单元，再应用补丁，并核对补丁的 sha256。
   - 说明文件：`build/e2e3-workers-20261106/w26-e3-transposec/work/manual-rewrites/01-02-bh-selfassign.md`。
   - W26 自己指出了一个它没有排除的另一种可能原因（Assert 漏列了还活着的局部变量）。这不影响等价性，只影响"为什么需要"的解释。
2. **建模假设（请知悉，不需要签字，但你可以否决）：** 原版 NEON kernel 读取了未初始化的向量 `v_3`。我们按"读出某个任意值"来建模（规则 R47），证明对任意值都成立；被存储的结果与这个值无关。严格按 C11 6.3.2.1p2，读取从未初始化的自动变量可能是 UB。如果把它当 UB，这对 kernel 就没有定义良好的语义。我们记为候选问题 `[VEKTO-L-候选]`，不对外报告。

## P-NaN-bits（2026-11-09 23:50Z 提出；**用户 2026-11-10 决定：先记录，暂不处理，后续有时间再处理**）：已批准包的 intrinsic 合同在 NaN 结果的**比特**上和硬件不符
- **事实**（W30、W31、W32 独立发现，都已在真机或 QEMU 上实测）：
  - QCP FloatLib 对浮点运算产生的 NaN 一律给出 `0x7F800001`，这是一个 signalling NaN，真实硬件从不产生它。真实硬件给出的是：RVV `0x7FC00000`；x86 是 quiet 化后的操作数 NaN 或 `0xFFC00000`；NEON 是 quiet 化后的操作数 NaN 或默认 NaN。
  - 编译器还会交换可交换运算的操作数，所以两个 NaN 相遇时，结果取哪一个也不确定。
  - 涉及的已批准包：W07、W08、W09、W10、W22、W27，以及 W02 的确定性 `mul`。
  - 各包的差分测试只比较"两边都是 NaN"，所以一直没有暴露出来。
- **影响判断**：
  - 各包 spec 的观察关系都是"数值相等，或两边都是 NaN"，不比较 NaN 的比特。所以只要 kernel 里没有任何操作**读取 NaN 的比特**（reinterpret 成整数、按位运算、按符号位选择、转整数），结论就不受影响。
  - 已经人工读过代码，暂时没发现会读 NaN 比特的地方。但这只是人工推演，没有形式化。W10 vsigmoid 里有 reinterpret，风险最高，正在实测。
- **选项**：
  - **(a) 推荐：** 保留这几项批准，在它们的 ledger 前提里写明"NaN 比特抽象"，也就是"合同不区分 NaN 的比特，忠实性只到'是否为 NaN'这一层"；再补整核端到端 NaN 差分作为证据（已在做）。哪个包的端到端测试出现不一致，或者代码里确实读了 NaN 比特，那个包就用统一库的关系式合同返工。
  - **(b)** 全部按统一库的关系式合同返工。这是最严格的做法，大约每个包 10–30 worker 小时。
  - **(c)** 只记录不处理。不推荐，审稿人可能会问。
- 以后的新包一律用统一库，那里 NaN 按硬件手册写，差分测试逐比特比较。

## P-QCP006-rule（2026-11-11 14:25Z 提出；**用户 22:30Z 决定：不做 R50，继续逐个补丁签字**）：do-while 崩溃要不要从"逐个签字"改成"规则工具"
- **背景：** 11-07 你决定 QCP 的 do-while 崩溃（QCP-006：do 里有带 Inv 的 for，for 后面紧跟 if，QCP 段错误）不设工具规则，改为逐个人工补丁、由你签字，并说过"超过 5–6 例再考虑规则"。
- **现在已经到 8 例：** E1 的 x32-transposec、qu8-rdsum、qs8-rdsum（vegeta 时期），E2/E3 的 s8-rmax HVX、W08 ibilinear（`c = c;`）、W26 transposec（`bh = bh;`，你已签字），以及这次 E1 的 c03 gemm/igemm 和 c04 conv-hwc2chw。
- **提议的规则 R50：** 在 do-while 循环体中，"带 Inv 的 for 结束后紧接着 if"的位置，插入一条对**已初始化**、非 volatile、地址未逃逸的局部标量的自赋值 `x = x;`。优先选 for 的循环变量或条件里用到的变量；找不到满足条件的变量就拒绝。自赋值不改变任何值和控制流，前提是变量已初始化，否则读取未初始化变量本身就是 UB，所以工具必须检查确定已初始化。每处改写由工具记录，加夹具和 QEMU 差分验证，和其他规则一样复检后才合入。
- **代价对比：** 维持逐个签字，每个 kernel 都要写补丁和等价说明、做 QEMU 对比、监督者预审、你签字；E1 剩下的几题里至少还有 2 个要走这个流程。改成规则后，你只审批这一次规则本身。
- **推荐：** 批准 R50。签过字的 W26 补丁保留不动，作为历史记录。

## P-c05-alpha（11-12，待签）：c05 maxpool A_fixed 的局部变量重命名补丁（QCP-007 绕行）
- 补丁：`build/e1-codex-20261111/c05-maxpool/work/proposals/A_fixed-qcp007-alpha.pending.patch`；说明：同目录 `REVIEW-QCP007-ALPHA.md`。
- 内容：首组 11 个局部变量 i0..i8、o、c 改名为 first_*（后续分组同名声明遮蔽首组），QCP 前端在同名遮蔽 + 状态切分时无法清理权限（标量最小复现：遮蔽 rc=1，不遮蔽 rc=0）。
- 监督者预审：aarch64 clang -O0 与 -O2 编译补丁前后，汇编逐字节相同（`/tmp/tmp.TeBDYLF0CT`），即词法绑定完全保持。不加 Require、不加公理。
- **用户签字（11-12）：批准**（原话："批准"）。补丁 sha256 前缀 1990b82dd53a8d57。

## P-QCP006-batch1（11-12，待签）：三个 QCP-006 自赋值兼容补丁
三个补丁形状完全相同：在 for 循环结束后、紧接的 `if (x != 0)` 之前插入 `x = x;`（x 为已初始化、未取址、非 volatile 的自动局部 size_t），只为绕开 QCP-006 前端崩溃。作用于规则工具输出，不进正式源码，登记为"QCP 前端绕行"。
| 包 | 补丁 | sha256 | 证据 |
|---|---|---|---|
| c03 gemm A | `c03-gemm-igemm/work/manual-rewrites/msg02t/03-gemm-neon-k-selfassign.patch`（`k = k;`） | 76a16984… | 监督者 7200 s 运行：QCP 生成 rc=0，越过原崩溃点 |
| c03 igemm A | `c03-gemm-igemm/work/manual-rewrites/msg02x/04-igemm-neon-k-selfassign.patch`（`k = k;`） | 6256fc22… | 越过原崩溃点；完整生成尚未通过 |
| c11 transposec A | `c11-x32-transposec/work/manual-rewrites/01-neon-bh-selfassign.patch`（`bh = bh;`） | db032f9a… | QCP 生成 rc=0（387 个 VC 字段）；原版/补丁 QEMU 差分 17,552 次一致 |
预审：自赋值读出已定义值写回同一变量，无其它副作用，不改变控制流、访存和输出。说明：c03 `SIGN-REQUEST-QCP006.md`、c11 `manual-rewrites/01-neon-bh-selfassign.md`。
- **用户签字（11-12）：三个全部批准**（原话："没问题没问题，同意同意"）。覆盖哈希：c03 gemm 76a16984…、c03 igemm 6256fc22…、c11 db032f9a…。

## P-c10-selfassign（11-12，待签）：c10 qu8-rdsum NEON 的 QCP-006 自赋值补丁
`build/e1-codex-20261111/c10-qu8-rdsum/work/manual-rewrites/01-neon-channels-selfassign/01-neon-channels-selfassign.patch`（sha256 3369259d…），在行循环结束后、`if (channels >= 8)` 前插入 `channels = channels;`。与已签的 c03/c11/W26 同形。说明：同目录 REVIEW.md。
- **用户签字（11-12）：批准**（原话："允许签字。"），补丁 sha256 3369259df35473e1dfa483725a47bc0fe75dbedb4f7e4ee4ed068ba0e69837ea。
- 11-13 待用户签字：w34 xx-pad 的 C-xp-4（输入输出不重叠，来源类别＝我们自己的选择），REPORT 附最小反例后提交。
- 11-13 待用户签字：w36 transposec 的 do-while 崩溃兼容补丁（每个 x86 源一个，同形状 bh = bh;），worker 交等价说明与 QEMU 差分后由监督者预审再问用户。
- [已裁定 11-13：B] 11-13 待用户决定：QCP 在"do { … for(…) … if(…) } while" 形状上段错误（rc=139），w26 曾用逐个签字的 `bh = bh;` 补丁绕过。本轮 w33、w34、w36、w37 都预计遇到。w34 建议做成规则工具的通用规则（do-while → while(1)/break，语义保持，有测试）。选项：A 继续逐个补丁逐个签字；B 批准一条通用工具规则（经监督者审查和字节级测试），之后不再逐个签字。监督者倾向 B，但这属于 QCP 绕法，须用户决定。
- [已裁定 11-15：批准规则 (a)] 11-15 待用户决定：w35 maxpool 的 x86 源在后续遍的嵌套块里重声明 `i0..i8, o, c`，QCP 按变量名命名内存格，遮蔽后 VC 不可证。w35 请求规则工具加 alpha 改名规则（T3，纯词法改名，语义不变，同 E1 c05 已签字的人工补丁思路）。这与 do-while 的 R58 同属"QCP 绕法做成工具规则"，请决定是否同样批准（opt-in、有测试、已批准包字节回归）。
- [已裁定 11-15：放宽到 95%] 11-15 待用户决定：Claude 周额度已到 81%（11-16 22:00 重置），按旧的 80% 规则调度器暂停 E2。是否放宽到例如 95%（与 5 小时窗口一致）。
- [已裁定 11-17：用户批准 A 的弱化形式——只假设 min/max 字段地址不同（或其 4 字节区域不重叠），不指定具体偏移] 11-16 待用户决定（c04 conv-hwc2chw）：原版 A 与 Bopt 不等价（有限数累加顺序：A=0x00000000，Bopt=0x3f800000，C/QEMU 反例可复现，L1 可达性已核对 XNNPACK 调用路径）。形式上 A/三档 B/比较器全部连通（每档 4775 字段），但"反例入口非空"的形式见证需要 params->scalar.min 与 max 地址不同；QCP 的抽象地址公理允许两字段地址相等，因此无法在不加前提的情况下给出完整形式见证。选项：A 登记为"不等价（具体 C/QEMU 反例 + 形式比较器连通），形式见证依赖标准 C 结构体布局前提 offsetof(max)=offsetof(min)+4（新增建模前提 M-xx，需用户签字）"；B 不加前提，只以 C/QEMU 反例登记不等价，形式部分标为 partial。监督者倾向 A：该前提是 C ABI 事实，只用于反例见证，不进入任何等价性结论。
- [已裁定 11-17：用户批准] 11-17 待用户决定（c04 续）：在 [VEKTO-M-field-distinct] 之外，QCP 的 float 存储还要求两个字段地址"有效"：非负、不越过地址上界、按 4 字节对齐（isvalidptr_float）。抽象字段模型推不出这一点（Coq 已给出满足全部现有公理但地址为 1/9 的解释）。是否把前提扩成"两个字段地址有效且 4 字节区域不重叠"（仍不指定偏移；只用于 originals_differ 反例见证）？
- ~~11-17 待用户签字：[VEKTO-M-local-aligned]（w35 maxpool）：源码局部数组 `padded` 带 GNU `__attribute__((aligned(16)))`；QCP 不解析该属性，工具 R64 删去属性并记入侧文件，单元在声明后插入 `qcp_assume_aligned(&padded[0],16)` 显式写出"编译器兑现 aligned 属性"这一前提，check.py 机械核对插入位置与侧文件一致。依据：GCC 文档对 aligned 属性的保证。~~ **11-20 用户批准**，已登记 CONDITIONS。
- ~~11-17 待用户决定（c03 GEMM）：R58 + 汇合 Assert 后 GEMM 三条仍在 64 GiB 处崩溃（rc=139，约 4.2 h）。选项：A 给 GEMM 单进程例外上限 128–192 GiB 再跑一次（三条并行最多约 0.6 TB，可改为顺序跑）；B IGEMM 单独成包，GEMM 登记为'QCP 资源上限，未完成'。~~ **11-20 用户：可以放宽（选 A）**；已按单进程 192 GiB 启动（e1sup-c03-gemm192，128/256 并行、512 随后）。
- ~~11-19 待用户签字：[VEKTO-C-xpw-align]（w37 x8-packw，x86 源）：源码余数块 `((uint32_t*) out)[nb] = b[nb]` 以 4 字节整数写入 int8 输出，C11 6.3.2.3p7 要求地址 4 字节对齐，故需前提 `packed_weights % 4 == 0 && extra_bytes % 4 == 0`。这是缩小输入域的条件；已让 w37 核对 XNNPACK 867d5a34 所有调用路径中 extra_bytes 与 packed_weights 的实际取值（notes/align-evidence.md），签字前不进 spec.c。~~ **11-20 用户批准**，已登记 CONDITIONS。
- ~~11-20 待用户签字：[VEKTO-M-ilp32]（所有 HVX 迁移）：Hexagon 是 ILP32（size_t/指针/long 为 32 位），QCP 只有 64 位（LP64）模型，HVX 目标代码在证明中按 LP64 语义建模。证明的输入域（尺寸 < 2^62 等）覆盖所有不发生 32 位回绕的调用；真实 Hexagon 上对象大小和地址都 < 2^32，有效指针运算不会回绕，所以对真实可达的调用两种语义一致，但 32 位回绕本身的行为不在证明内。这一前提此前在已批准的 4 个 HVX 迁移（w06 x8-lut、w33 x32-unpool、w34 xx-pad、w37 x8-packw）里是隐含的，没有登记——是我的疏漏；w35 maxpool HVX 首次明确提出。签字后补登记到这 4 个批准记录和 CONDITIONS；另需规则工具让 R66 在 HVX 单元上按 LP64 模型改写 `(ptrdiff_t) size_t` 转换（w35 的唯一阻塞）。~~ **11-22 用户已签字**，已登记 CONDITIONS 并补到 4 个 APPROVAL。

## P-NSV（2026-11-29，新服务器，早上请看）
1. **安装系统工具（需要 root）：** `sudo apt-get install -y time bubblewrap`。`/usr/bin/time` 被 GEMM 生成脚本和许多门禁脚本写死，不装就跑不了 GEMM 生成和旧包的复检；bubblewrap 是 Codex 沙箱用的（目前用的是它自带的）。可选：`clang`。
2. **开启 linger：** `sudo loginctl enable-linger ycsun`。现在是 Linger=no，你一退出登录，所有用户服务（GEMM 长跑、worker）都会被整体杀掉，11-23 那次就是这样。
3. ~~Codex 的 30%~~：**已解决（11-29 23:03Z）**，用户确认是"剩余 ≥30%"，停止线改为已用 70%。
4. **可复现性缺口（10:35Z 更正：c14 钉住的工具版本找到了，在 `build/e2e3-workers-20261106/rechecks/w05-v121-repo-v119-backup/rvv_ptr_lower.py`（v1.19，sha 一致）。所以缺口比最初估计的小：旧版本工具可能都在 rechecks 的备份目录里，只是包本身没有自带。）** 部分已批准 E1 包只钉了仓库规则工具的 sha，那个工具版本已经找不到了。建议：用当前工具重新生成 lowering 结果，和包里存档的 lowered 单元逐字节比较；一致就视为可复现，不一致的逐个处理。等你同意后，由监督者来做。
