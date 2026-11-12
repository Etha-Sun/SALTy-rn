# W26 / E3-35：x32-transposec 4x4，NEON tbl128 ↔ SSE（第 1 轮报告）

## 结论

**（第 7 轮更新，见文末“第 7 轮”）：包已装配完整；除整包 `check.py` 的一次完整运行（见文末）外，各门禁在新目录里逐项通过；最终状态以文末第 7 轮为准。以下为第 2 轮的历史结论。**

**未完成（第 2 轮中期）：证明包仍受两项工具缺口阻塞（A 侧 G-T5，B 侧 G-T4/R38 等 v1.13）；与工具无关的部分（Coq 几何库、NEON 合同库及其 4400 例差分、诊断单元的 QCP 符号执行）在推进。没有任何 `check.py` 结果可作证据，没有证明完成的 kernel。**

- 差分测试：在 XNNPACK 调用约定内（以及超出 assert 的 E 段）A（NEON tbl128）与 B（SSE）逐字节相同。
- 阻塞 1（B 侧）：规则工具 v1.11.0 拒绝 `x32-transposec-4x4-sse.c`（`_MM_TRANSPOSE4_PS` 语句宏，R31 拒绝），见 G-T4。
- 阻塞 2（A 侧）：`--isa neon` 目前没有 X-C 输出，BRIEF 指明等待 v1.12。本机仓库中工具仍是 1.11.0（`TOOL_VERSION = "rvv_ptr_lower 1.11.0"`）。
- 未手改源码，未写临时改写脚本，未削弱规格。

## 被验证对象

| 名称 | 文件 | sha256 |
|---|---|---|
| A | `impl/x32-transposec-4x4-aarch64-neon-tbl128.c` | `87c1e13408f7526fb4be25278bdd8c084f6e6f9fb8d0cae08e4bcfdb9aad52e8` |
| B | `impl/x32-transposec-4x4-sse.c` | `c0642bb051ff33118cdc6fcc636ccefaeeca613e5f421370dbd67f21b7060a67` |

两者都是 XNNPACK `867d5a34` 下的原文件逐字节拷贝（与 `benchmark/XNNPACK/src/x32-transposec/` 一致）。可选的 AVX 8x8 未做。

语义（读源码与差分共同确认）：输出 `(j,i)` 单元（字节偏移 `j*os + 4i`）取输入偏移 `i*is + 4j` 处的 32 位字；`block_width<4` 时 `o1/o2/o3 = o0` 别名，存储顺序 o3,o2,o1,o0，故后写者覆盖，结果与"只写 bw 列"一致；`block_width==0` 的行为与 1 相同（do-while 先执行一次）；读越界最多越过最后元素 12 字节（内容不影响输出，见下）。XNNPACK 调用方（`operator-run.c: xnn_compute_transposec_2d`）以 `tile_i, tile_j` 作为 `block_width, block_height`，tile 非空，stride 为元素字节数的倍数。

## 差分测试

文件：`difftest/dt.c`、`difftest/build.sh`、`difftest/run.sh`；日志 `logs/difftest_L0.log`、`logs/difftest_L1_nd.log`；输出 `difftest/bin/{sse,neon}[_nd]_L{0,1}_{O0,O2}.txt`。
编译：B 用 gcc `-msse2`，A 用 `zig cc -target aarch64-linux-musl -static` 并在 `qemu-aarch64-static` 下运行；O0、O2 各一次。每个用例输出一行（输出缓冲区 FNV 哈希、第二份输入（越界字节不同）下的哈希、检查位）。

每个用例做的检查：
1. 与参考转置逐元素比较（`bad&1`）；转置区域之外的字节保持填充值（`bad&2`）。
2. 两份输入拷贝，有效元素相同、其余字节（含越界读到的字节）不同，两次输出必须逐字节相同（`bad&4`）。
3. 换填充值再跑一次，已写入的字节必须一致（`bad&8`）；守卫字节不得被改（`bad&16`）。
4. 元素值包含随机值与特殊值（NaN 的多种载荷、±Inf、±0、次正规数、全 1、全 0）；纯数据搬运，故比较是按比特的相等。

用例分段：A 段 bw,bh=1..33 × 各 6 种对齐 stride；B1/B2 段宽或高为 1 时 stride 不受约束（含 0、1、2、3 等）；C 段非 4 倍数的字节 stride；D 段宽或高为 0；E 段低于 assert 下界的 stride（仅 NDEBUG 构建，level 1）；F 段随机尺寸 1..70，stride 随机多出 0..19 个字。

结果（md5 为整份输出文本）：

| 运行 | 用例数 | fail | NEON vs SSE | md5 |
|---|---|---|---|---|
| level 0（assert 开），O0/O2 | 56413 | 9 | 四份文件完全相同 | `636336cecd63da74f6a60fb89938b52f` |
| level 1（NDEBUG，含 E 段），O0/O2 | 56541 | 9 | 四份文件完全相同 | `82057845d1feb24b2e53df24a3bebd4d` |

- 9 个 fail 全是 D 段 `block_width=0` 的用例（`bad=4`：输出依赖越界读到的输入字节），A、B 两侧一致地出现，且超出 XNNPACK 调用约定（tile 非空）。这一条要在 `spec.c` 中以 `block_width >= 1` 作为输入域，属于 `[VEKTO-C-候选]`，依据：`xnn_compute_transposec_2d` 的 tile 取自 `tile_i, tile_j`（我在上一阶段读过 `operator-run.c`；尚未逐行重新核对 tile 下界为 1 的论证，交监督者核对）；asserts 与测试 `xN-transpose.cc` 用 stride 为元素字节的倍数。这是候选，交监督者审核；尚未写入任何 `spec.c`。
- 所有在约定内的用例（A、B1、B2、C、F）A 与 B 位级相同，且与参考转置一致；C 段（非对齐 stride）也相同。E 段（低于 assert 下界）A、B 同样逐字节一致。
- 更正：本轮早先曾得到 md5 不同的 level 0 结果，原因是 harness 里 F 段对 `rnd()` 的求值次序未定义（同一表达式里多个 `rnd()` 调用），已改为分语句；上表是修复后重新运行的结果（文件时间戳 22:53–22:56，晚于 `dt.c` 的 22:50 修改）。

## 规则工具状态

- B（SSE）：`rvv_ptr_lower --isa x86` 对原文件输出 REJECTED，记录在 `scratch/t1x/x32-transposec-4x4-sse.lowering.json`：`R31: vector call in the condition, header or unbraced body of a DoStmt`。
- A（NEON）：`--isa neon` 只产生规范化输出（12 处改写：4×R17 静态常量数组、8×R29），见 `scratch/t1n/`，没有向量出参化。
- 最小复现：`scratch/repro_g_t4/m.c`（9 行：四次 `_mm_loadu_ps`、一次 `_MM_TRANSPOSE4_PS(v0,v1,v2,v3);`、四次 `_mm_storeu_ps`），命令
  `python3 -I tools/rvv_ptr_lower/rvv_ptr_lower.py m.c --out-dir out --isa x86` → `REJECTED ... R31 vector call in the condition, header or unbraced body of a DoStmt`。

## G-T4：工具缺口（需要监督者裁定）

`_MM_TRANSPOSE4_PS(row0,row1,row2,row3)` 是 x86 内部头文件里的语句宏，展开为 `do { __m128 tmp3, tmp2, tmp1, tmp0; tmp0 = _mm_unpacklo_ps(r0,r1); tmp2 = _mm_unpacklo_ps(r2,r3); tmp1 = _mm_unpackhi_ps(r0,r1); tmp3 = _mm_unpackhi_ps(r2,r3); r0 = _mm_movelh_ps(tmp0,tmp2); r1 = _mm_movehl_ps(tmp2,tmp0); r2 = _mm_movelh_ps(tmp1,tmp3); r3 = _mm_movehl_ps(tmp3,tmp1); } while (0)`（取自 zig 自带 clang 头 `xmmintrin.h:3157`）（gcc 头用 `__builtin_ia32_*`，写法不同、语义相同）。工具把这个 `do{}while(0)` 当作真正的 DoStmt，R31 规定 DoStmt 内不改写向量调用，于是整个 kernel 被拒绝。

推荐方案（按优先级）：
1. **新规则：x86 语句宏展开（类似 R12）。** 在 `--isa x86` 下把 `_MM_TRANSPOSE4_PS(a,b,c,d);` 作为 `do{...}while(0)` 单次执行体展开成其花括号内容（等价于普通复合语句，因为体内没有 break/continue，条件恒为 0）。展开后的 8 条向量调用交给 R31/X-C，由 `unpacklo_ps/unpackhi_ps/movelh_ps/movehl_ps` 的 intrinsic 合同证明。语义依据：C11 6.8.5.2，`do S while(0)` 且 S 无 `break/continue` 时等价于执行一次 S；宏的定义由真实头文件给出，规则需要检查展开文本与头文件一致。
2. 备选：把该宏当作一个整体操作，改写为 `qcp_MM_TRANSPOSE4_PS(&a,&b,&c,&d)`，合同是"四个出参 = 具名 Coq 函数 `transpose4x4` 作用于四个输入 lane"，并对真实指令做差分测试（该宏本身就是 `_MM_TRANSPOSE4_PS` 的整体语义）。代价是信任基础多一条合同，但实际等价于展开后的 8 条合同复合。

我没有在包里手工展开该宏（那是手改源码）。只会在 `scratch/` 里手工展开用于诊断 QCP 的规模和循环不变式设计，且不放入包。

## NEON 侧要点（给监督者的问题）

1. 包要等 v1.12（`--isa neon` 的 X-C 输出）。
2. A 的尾部分支（bh = 1..3）里 `uint8x16x4_t v;` 的 `val[3]` 没有初始化，却被 `vqtbl4q_u8(v, vperm_k)` 读取。按转置语义，每个输出字的第 4 个字来自第 4 行（`val[3]`），而尾部只存储前 `bh` 个字（`vst1_u8`、`vst1_lane_u32` 都只写 8/4 字节且不超过 `bh` 个字），所以依赖 `val[3]` 的 lane 不会被存储。需要一份"表 3 任意"的合同：`vqtbl4q_u8` 的结果 lane 是具名函数作用于 64 字节表，证明时用引理说明被存储的字不依赖 `val[3]`。需要裁定：（a）合同接受任意（未指定）`val[3]`，输入当任意字节，后续引理证明被存储部分与它无关；（b）工具对未初始化 lane 拒绝。我推荐（a）：这是读未初始化 NEON 局部变量的值，在实现上就是任意值而非陷阱；但需要监督者确认"未初始化 lane = 任意字节"这条前提可以写进 ledger。（我没有验证每个 tail 分支的存储宽度与上面一致，以实际证明为准。）
3. NEON 的 `vst1_lane_u32((void*)...)`、字节指针存储需要字节数组模型；SSE 一侧同样用字节数组，两侧才能共用输出观察关系。

## 设计（实现时采用，尚未实现）

- 内存：输入、输出都用字节数组；两个输出缓冲区从相同的旧内容开始，整体比较（观察关系是"逐字节相同"）。字节 stride 任意（含非对齐），因为纯数据搬运。
- 证明路线：两个 kernel 各自证明等于同一个 Coq 函数 `xt_result`（几何：`o(j*os+4i..+3) = i(i*is+4j..+3)`），再由 `equivalent` 的桥接得到 A、B 逐字节相同。晚期合并只依赖这一个模型，避免 A、B 直接互相比较时的不变式爆炸。
- 车道层：NEON 的 `vqtbl4q_u8` 与四张 pos 表等于 4×4 字转置；SSE 的 `_MM_TRANSPOSE4_PS` 同样等于字转置。
- 辅助函数：`doz`、`round_down_po2`（`math.h`）必须有被证明的函数体，且用门禁把 shim 文本与 `math.h` 比对。
- 无符号回绕：循环里 `input_reset`、`output_reset` 有意回绕，QCP 把 64 位无符号运算建模为 `unsigned_last_nbits(x,64)`（探针 `scratch/q1/p1.c`、`scratch/q1/q/p1_goal.v` 已确认），不产生溢出前置条件，不会被卡住。

## 修改清单

- 规则工具输出：无（B 被拒绝；A 只有规范化探针，在 `scratch/`，不进包）。
- 新增条件：仅一条候选，`block_width >= 1`（见上），尚未写入 spec.c。
- 新增 shim：无。
- 包内文件：只有 `impl/`。`spec.c`、`spec/`、`proof/`、`ledger.json`、`proof/check.py` 均未创建，因此没有 `check.py` 命令和退出码。
- B1 扫描（`scan_goal.py`）：没有 goal 文件，未运行。

## 发现的问题与下一步

- G-T4（上）；NEON X-C 缺失；`val[3]` 合同问题。
- QCP do-while 崩溃风险：A、B 的外层循环都是 do-while（`block_width != 0`），后续符号执行时若崩溃，按人工审核兼容改写流程处理，不会自行改写。
- 下一步：等监督者对 G-T4 的裁定与 v1.12。在此期间可先做与工具无关的 Coq 部分：字转置函数及 NEON/SSE 车道层引理、几何模型 `xt_result`、SSE 合同库（`unpacklo_ps` 等）及其对真实指令的差分测试；这些在包结构确定后即可复用。
- 重试记录：沙箱限制了 `$VAR`、`$()`；差分后台任务第一次因 cwd 重置失败（改用绝对路径后成功）；harness 的 F 段求值序问题已更正（见上）。


---

# 第 2 轮（中期更新）

## 监督者裁定与工具状态

- 裁定（MSG-03、NEON-XC-READY、TOOLS-1121-READY）已采纳：G-T4 由 R38（v1.13）处理；`val[3]` 用"表 3 任意"合同并附 findings 观察；`block_width >= 1` 保持 `[VEKTO-C-候选]`；NEON 用 `config-neon-xc.json`；v1.12.1 的包生成后要重新生成并扫 B1。
- 仓库工具现为 `rvv_ptr_lower 1.12.1`（`TOOL_VERSION` 已核对），v1.13（R38 的 x86 部分、G1、G5、R31 `XNN_SIMD_CONST_F32`、R34）尚未合入。
- **G-T5（A 侧新缺口，v1.12.1 复现）：** 真实 NEON 单元里 `uint8x16x4_t v; v.val[k] = vld1q_u8(..); ... vqtbl4q_u8(v, idx)`（以及尾部 `val[3]` 未初始化）被 R31 以 `ArraySubscriptExpr` 拒绝。最小复现 `scratch/repro_g_t5/m.c`，日志 `scratch/repro_g_t5/out2/m.lowering.json`。规则草案 **R39（元组局部变量标量化）**：对形如 `T v;`（T 是 `uint8x16x4_t` 一类 ARM 向量元组，且 `v` 只通过 `v.val[<整数字面量>]` 访问、不取地址、不整体赋值/按值传给非 `vqtbl4q4_*` 的函数）的局部变量，把每个 `v.val[k]` 改写成独立向量局部变量 `v_k`，把 `vqtbl4q_u8(v, idx)` 改写成出参形式 `qcpo_vqtbl4q4_u8(&r,&v_0,&v_1,&v_2,&v_3,&idx)`。语义依据：元组是四个独立 128 位寄存器值的聚合，`v.val[k]` 只是第 k 个分量（ACLE），改写不改变任何分量的读写序；未初始化分量保持未初始化（对应合同里"任意值"）。该规则不对原文做任何更改，仍由工具完成。
- 诊断单元（不进包）：`scratch/diag/out/unitA_d.normalized.c` 是把元组手工换成 `v_0..v_3` 的**仅诊断用**文件（尾部 `v_3` 从 `i2` 载入，不是 `val[3]` 未初始化的原语义），用来推进证明脚本和 QCP 规模摸底，不作为证据。

## QCP 摸底（诊断单元）

- 整单元符号执行 rc=0（`scratch/d1/u10b.c`，日志 `scratch/d1/o10b/qcp.log`）：没有路径合并时 >900 s 不收敛，加 A1/A2 两处 Assert 合并路径后约 6 分钟；生成 goal 6.5 MB，其中 356 条 QCP 自动证明、97 条需手证（56 条内存界、33 条蕴含、其余为 doz/is_po2/round_down_po2 的 return）。
- QCP 行为（发给监督者的 QCP 缺陷/限制记录）：
  1. do-while 后接内层 for 的 Inv 再接 `if` 会段错误；插入无操作 `bh = bh;` 可避免（匹配 W08 的 pK6/pK8），按人工审核兼容改写流程处理，补丁与等价说明待写入 `manual-rewrites/`，尚未签字。
  2. Require 里含 `||` 的纯断言之后任何 `@pre` 失败；用幽灵 With 变量代替。
  3. QCP 的纯算术求解器不处理按位 `&`；位事实写进 Inv（`(bh & 2) == bh % 4 / 2 * 2`），用 `XtBits.v` 证明。
  4. Assert 必须提到作用域内每个局部变量（`x == x`）。
  5. `void*` 指针算术在标注里会让 VC 打印器崩溃（"unsupported sizeof type 0"）；改用幽灵地址 `A`（`scratch/d1/toy3`）。
  6. `UCharArray::full` 不带"元素是字节"与 `Zlength` 事实，须作为纯前提显式携带。
  7. 基于 `infer()` 的成对匹配策略在原子多时爆炸（见 memory 记录）。

## Coq 库（`coq/XtLib/`，均已编译通过、无 Admitted）

- `XtBase.v`（字节内存、`xt_part`/`xt_result` 几何）、`XtNeon.v`（NEON 具名函数）、`XtBits.v`（`Z.land` 引理）、`XtLane.v`（`tbl4` 与 `xt_pos` 的逐字节引理）、`XtGeom.v`（**`xt_phase`：四次别名感知的列存储把 `xt_part … ir` 推进到 `xt_part … (ir+nr)`**，覆盖 bw=1、bw=2、bw=3、bw>=4 与 nr=1/2/4，tile 与两种尾部共用）。
- NEON 合同库 `contracts/neon/neon_xc.h`：9 个 intrinsic 合同，返回/写出 lane = 具名 Coq 函数；对真实指令（zig cc aarch64 + qemu-aarch64）的差分共 4400 例（ld16/put16/put8/lane 各 400，tbl4 1600，low/high/reint 各 400），脚本 `difftest_contracts/neon/gen_check.py`，结果 `out_a64.txt`，生成的 `NeonDiff.v` 编译通过，全部一致。
- SSE 合同库 `contracts/x86/` 尚未写（等 R38 之后能确定实际 intrinsic 集合）。

## 当前阻塞与下一步

- 阻塞：真实 A 单元需要 R39；真实 B 单元需要 R38（v1.13）。两者的最小复现已就位（`scratch/repro_g_t5`、`scratch/repro_g_t4`）。按监督者指示，不手改源码、不写临时改写脚本。
- 推进中：诊断单元的 97 条手证 VC（生成器按 goal 文本分发，不依赖 VC 编号）；Inv 里补 `Zlength(IN)==xt_nin`、`Zlength(OLD)==xt_nout`、`xt_bytes(IN)==1` 与 `0<=IS<2^64` 等前提；之后是 SSE 合同库与差分。
- 前提登记（待写入 ledger，请监督者核对）：字节内存模型（输入与输出各是一次完整分配，`PI+nin<=2^64`、`PO+nout<=2^64` 不回绕）；kernel 合同带 XNN_ASSERT 事实 `BW==1 || 4*BH<=OS`、`BH==1 || 4*BW<=IS`（`qcp_assert` 的前置条件）；`block_width>=1`（候选）。
- `val[3]` findings 观察（不是 bug 结论）：NEON 尾部 `vqtbl4q_u8` 读到未初始化的 `val[3]`，可能是 C11 的不确定值用法；被存储的字不依赖它（`vst1_u8` 存 2 字、`vst1_lane_u32` 存 1 字，word 3 从不存储）。这一条待工具能生成真实单元后，按 R39 + 任意表合同验证，并把引理（存储字与 T3 无关）证出来。
- B1 扫描：尚无最终 goal 文件，未运行 `scan_goal.py`。

# 第 3 轮（Coq 数学核心完成；真实单元仍被工具缺口阻塞）

## 结论

**阻塞（工具）。** 与 NEON/SSE 两侧都无关的数学核心已全部证完（无 Admitted、无 Axiom）；但真实 A 单元需要 R39、真实 B 单元需要 R38（v1.13），仓库工具仍是 `rvv_ptr_lower 1.12.1`（本轮再次核对 `TOOL_VERSION`），所以还不能生成要进包的被证程序，包未完成，`check.py` 未写，B1 扫描无对象。我没有手改源码、没有写临时改写脚本。

## 本轮新增（均 `cq.sh` 编译通过，`grep Admitted|admit|Axiom` 无命中）

- `coq/XtLib/XtVec.v`：指令级引理。`xt_tbl4_full`（tile：`tbl4(ld16×4, xt_pos k)` 的逐字节 = `xt_cv`）、`xt_tbl4_low8`（低 8 字节，表 2/3 任意）、`xt_tbl4_word`（off=0/8 时 `reinterpret` 后 lane 0 的 4 字节，只要求被取行是真实 load，其余三张表任意，含 `val[3]` 未初始化的情形）、`xt_bytes_Znth`/`xt_cv_byte`（`xt_bytes IN = 1` 下任意下标的元素在 [0,256)，越界取默认 0 也成立，因此不需要额外的下标界前提）。
- `coq/XtLib/XtKernel.v`：与 QCP VC 里 `xt_put` 链同形的阶段引理：`xt_tile`（四次 `vst1q_u8` 把 `xt_part … ir` 推到 `ir+4`）、`xt_tail2`（四次 `vst1_u8` 低半，`T2`/`T3` 任意、长度 16）、`xt_word_low`/`xt_word_high`（`bh=1` 取低半、`bh=3` 取高半的 `vst1_lane_u32` 字，`T1..T3` 或 `T0,T1,T3` 任意）、`xt_step1`（1 行步进，`ir'=ir` 或 `ir+2`）。结合 `xt_part_adv`，tile → 尾部 → 列组前进的整条链已有 Coq 引理，且尾部结果与 `val[3]`（表 3）无关，即 findings 里"被存储的字不依赖未初始化 `val[3]`"这一条已有可复用的证明。

## 仍待办（按依赖顺序）

1. 工具：R39（G-T5）与 R38（G-T4）落地后，用 `--isa neon --preprocessed --config config-neon-xc.json`（记 sha256）与 SSE 规则生成真实单元；同时校验真实单元的 VC 形状与诊断单元 `scratch/d1/u10b.c` 一致。
2. 按 goal 文本分发的 VC 生成器（诊断单元已摸清 97 条：56 条内存界、33 条蕴含、其余 doz/is_po2/round_down_po2 返回值），各 Assert/Inv 补纯事实束 F（`1<=BW`、`1<=BH`、`BW==1||4*BH<=OS`、`BH==1||4*BW<=IS`、步长/指针不回绕、`Zlength IN==nin`、`Zlength OLD==nout`、`xt_bytes IN==1`）。
3. SSE 合同库（`contracts/x86/`）、差分测试、同一套 Assert/Inv 方案。
4. do-while 崩溃的 `manual-rewrites/` 补丁与说明（待监督者预审、用户签字），`check.py` 门禁，`ledger.json`，`scan_goal.py` B1 扫描，空目录 `check.py --jobs 32` rc=0。
5. 仍欠监督者的：`block_width>=1` 由 `xnn_compute_transposec_2d` 逐行推导。

## 请监督者裁定/协助

- 若 v1.13（R38）与 R39 预计在近期合入，请通知我，我立即生成真实单元并推进第 2–4 项；在此之前我无法在不违反"不改源码/不写临时改写工具"的前提下继续真实单元的证明。
- 可选替代：若希望我先用诊断单元把第 2 项（VC 生成器与 SSE 合同库）提前做好以缩短后续时间，请明确批准（诊断单元只作开发辅助，不作为证据）。

# 第 4 轮（v1.14 恢复后；进行中）

## 工具生成（仓库工具 v1.14.0，sha256 `6c77a19e…fedd3`；`config-neon-xc.json` sha256 `df022550…cab7`）

- NEON：`gcc -E -P -CC -nostdinc -I shim/include -I impl scratch/real/unit-neon.c` 之后跑 `rvv_ptr_lower.py --isa neon --preprocessed --config config-neon-xc.json --entry xnn_x32_transposec_ukernel__4x4_aarch64_neon_tbl128`：**OK，93 处重写，0 拒绝**（R44 把元组变成 `v_0..v_3` 与 `qcpo_vqtbl4q_u8(&r,&v_0,&v_1,&v_2,&v_3,&idx)`）。输出在 `scratch/real/neon/tool/`。
- SSE：用 `shim/include-x86/xmmintrin.h`（`_MM_TRANSPOSE4_PS` 取自 zig clang 20.1.2 头文件 xmmintrin.h:3157 的文本）预处理，`--isa x86 --preprocessed --entry xnn_x32_transposec_ukernel__4x4_sse`：**OK，79 处重写，0 拒绝**（R39 去 `do{}while(0)` 壳）。输出在 `scratch/real/sse/tool/`。G-T4 已由 v1.13 解决。

## 新缺口 G-T6（需要监督者裁定）：真实 NEON 单元的尾部 `v_3` 未初始化

真实单元尾部是 `uint8x16_t v_0; … v_3;`，只给 `v_0,v_1,v_2` 调用 `qcpo_vld1q_u8`，随后 `qcpo_vqtbl4q_u8(&vres, &v_0,&v_1,&v_2,&v_3,&vperm)` 读取未初始化的 `v_3`（源码里 `v.val[3]` 未赋值，XNNPACK 原样如此）。

- 现象：intrinsic 合同要求 `UCharArray::full(a3->s,16,T3)` 时，QCP 在尾部那次调用报 `Cannot derive the precondition of function qcpo_vqtbl4q_u8`，此时调用者只有 `UndefStructPreduint8x16_t(v_3)`。最小复现：`scratch/repro_val3/m_fail.c`（日志 `o_fail/qcp.log:29`）。
- 试过但不可行的合同写法：(a) Require 里写 `(F==1 && full(a3,T3)) || (F==0 && undef_full(a3))`，QCP 只取第一个分支（`0 == 1`）；(b) 整个 Require 写成顶层 `||`，同样只取第一个分支；(c) a3 写成 `mixed_full`，加 full→mixed、undef→mixed 策略：tile 通过，尾部仍卡在要把 `UndefStructPre` 结构谓词展开成 `undef_full`，而且下游所有合同（`vget_low` 等）都要改成 mixed，代价太大。
- **推荐方案（新规则 R47，草案）：** 对"声明后没有初始化、之后被当作输入读取"的向量局部变量 `uint8x16_t v_3;`，在声明后插入 `qcpo_vindet_u8x16(&v_3);`。库合同：`Require UCharArray::undef_full(qcp_r->s,16)`，`Ensure exists (V : list Z), Zlength(V) == 16 && UCharArray::full(qcp_r@pre->s,16,V)`。语义依据：unsigned char 没有陷阱表示，未初始化对象的值是不确定值（C11 6.2.6.1p5、6.7.9p10），读取它得到某个 [0,256) 的值；这正是监督者之前裁定的"val[3] 用任意值建模"。证明里 `V` 任意：我的 `xt_tbl4_low8`、`xt_word_low`、`xt_word_high` 引理对任意 T3 成立，被存储的字与 T3 无关。`scratch/repro_val3/m_ok.c` 手工插入该调用后，QCP 符号执行 `Successfully finished symbolic execution`（仅作可行性验证，不进包）。
- 本轮其余进展（均不依赖 R47）：
  - SSE 的 Coq 数学核心完成并编译：`XtSse.v`（`sse_loadu/bytes/unpacklo/unpackhi/movelh/movehl/zero`）、`XtSseVec.v`、`XtSseKernel.v`（`sse_tile`、`sse_tail2`、`sse_step_low`、`sse_step_high`，与 NEON 共用 `xt_phase`）。
  - `XtMem.v`：从 QCP 数组谓词推出 `UCharArray::full ⊢ Zlength l = n` 与 `xt_bytes l = 1`（字节取值 0..255），即这两条事实是推出的而不是新增前提。
  - `XtResult.v` + `spec/observation.v`：`xt_related`（只比较写出的字节，两个输出缓冲区的初始内容可不同）与 `xt_result_related`。
  - SSE 合同库 `contracts/x86/sse_xc.h`（10 个合同，数组字段 `UIntArray` 表示）与差分 `difftest_contracts/x86/`（真实 gcc `-msse2` intrinsic，6501 例含整个 `_MM_TRANSPOSE4_PS` 宏，`SseDiff.v` 编译通过）。
  - SSE 注解生成器 `scratch/real/gen_sse.py`；整核 QCP 符号执行（带与不带 `bh = bh;` 两份）在后台运行；NEON 诊断单元（手工插入 R47 调用，仅开发用）同样在后台运行。
  - `block_width >= 1` 依据：`xnn_compute_transposec_2d`（operator-run.c:36-47）把 `tile_i, tile_j` 原样作为 `block_width, block_height` 传入；`transpose-nd.c:249-257` 对任一维为 0 的形状直接置 `xnn_run_state_skip` 不调用 ukernel；非空范围的 tile 大小来自 `pthreadpool_parallelize_2d_tile_2d_dynamic`，其源码本机未 vendor（`third_party/pthreadpool` 只有 README），tile ≥ 1 这一点我没法在本机核对，请监督者复核。`block_height >= 1` 同理（`bh = 0` 的差分结果 A、B 一致，但我的 Inv 里数组长度公式在 `bh = 0` 时会出现负长度，所以同样作为候选条件列出）。
- 请监督者裁定：同意 R47（由 W05 或规则工具维护者实现），还是接受别的方案。R47 落地前，真实 NEON 单元的符号执行无法完成；SSE 侧不受影响，我继续做 SSE 和证明开发（NEON 侧用"诊断单元 + 手工插入 R47 调用"开发证明脚本，诊断单元不进包）。

## 第 4 轮追加（QCP 结果与证明基础设施，2026-11-09 03:50）

- **do-while 段错误已复现（需要 manual-rewrites）：** SSE 真实单元（仓库工具输出 + 只加注释的注解）整核 QCP：不带 `bh = bh;` → `rc=139`（段错误，日志 `scratch/real/osse_nm2/qcp.log`）；在内层 for 后、`if (bh != 0)` 前插入无操作 `bh = bh;` → `Successfully finished symbolic execution`，约 7 分钟，goal 5.3 MB，QCP 自动列出 235 条"auto"桩和 94 条需手证的 VC（`scratch/real/osse2/`）。这与 W08 的 pK6/pK8 现象一致。按规定，补丁走 `manual-rewrites/NN-*.patch` + `.md`，列为"待人工审核"，用户签字前包不能算完成；NEON 单元尚未单独做无补丁试验（预期相同）。
- **NEON 诊断单元（真实工具输出 + 手工插入 R47 的 `qcpo_vindet_u8x16` 调用 + `bh = bh;`，仅开发用）整核符号执行也通过**（`scratch/real/oneon2/`，约 12 分钟）。这说明 R47 合同在整核上可行。
- **注解发现的两个 QCP 行为：** (1) `float*` 指针在 Inv 里写 `o0 + xt_ok(...)` 会按 `sizeof(float)` 缩放，改用幽灵 `PO` 写字节偏移；(2) Assert/Inv 里放纯 `||`（`BW == 1 || 4*BH <= OS`）会让 QCP 展开成多个分支并报 "every entailment post branch inconsistent"，改为 `xt_strideok(BW,BH,OS) == 1 && xt_strideok(BH,BW,IS) == 1`（Coq 函数，机械可证），kernel Require 仍保留原 `||`。
- **auto 桩全是 `Admitted`：** `*_proof_auto.v` 里的 235 条也要自己证。我写了通用战术库 `coq/XtLib/XtAuto.v`（`xt_strideok`/`xt_ok` 分情况、`÷`→`/`、`unsigned_last_nbits`→`mod` 并用 `Z.mod_small` 去回绕、对步长乘积和 `/4` 单调性补事实后交给 lia）、`XtAutoSse.v`（`UndefStructPred__m128` 的展开，用已批准的 `addr_of_arrow_field` 经 `csimpl`）、`XtModelSse.v/XtModelNeon.v`（`UndefStructPred*` 模型，W10 的数组字段定义）。当前对 SSE 的内存界类 VC（wit 18/22/43/44/142）已通过（每条约 2 分钟，其中 `pre_process; entailer!` 约 100 秒），输出写内存界类（wit 30/70/118）仍在调。4 条 strategy（UChar/UInt 的 full-full 与 full→undef）已证（`strat_sse/xt_sse_strategy_proof.v`）。
- SSE 单元的 94 条手证 VC 形状已看过：形如"完整蕴含 ∨ 去掉堆后的纯目标"，其中堆对堆的列表等式（`xt_part` 的推进）将用 `XtSseKernel.v` 的 `sse_tile/sse_tail2/sse_step_low/sse_step_high` 加 `xt_part_adv` 证。

## 第 4 轮结束时的状态（2026-11-10，诚实小结；包仍未完成）

**结论：未完成（SSE 侧证明约 1/3，NEON 侧等 R47，门禁/规格/桥接/ledger 尚未写）。没有任何 `check.py` 结果可作证据。**

已有（均可复现，脚本在 `scratch/real/`、库在 `coq/XtLib/`）：
1. 真实单元：仓库工具 v1.14.0 对 NEON（`config-neon-xc.json`）与 SSE 两侧都 0 拒绝；加只含注释的注解后 QCP 整核符号执行通过：SSE（带 `bh = bh;`）约 7 分钟，goal 5.3 MB，235 条 auto 桩 + 94 条手证；NEON 诊断单元（含 R47 合同）约 12 分钟。SSE 不带 `bh = bh;` 时 QCP 段错误（rc=139，`scratch/real/osse_nm2/qcp.log`），所以需要 `manual-rewrites/` 补丁（**尚未写，待监督者预审、用户签字**）。
2. Coq 数学核心（无 Admitted/Axiom）：`XtBase/XtGeom/XtLane/XtBits`（`xt_phase`、`xt_part_adv`、`xt_part_zero`）、NEON `XtNeon/XtVec/XtKernel`、SSE `XtSse/XtSseVec/XtSseKernel/XtSseVc`、`XtMem`（数组谓词推出 `Zlength` 与字节范围）、`XtResult` + `spec/observation.v`（两侧输出相关）。SSE 合同库 `contracts/x86/sse_xc.h` 与 6501 例差分（gcc `-msse2`，含 `_MM_TRANSPOSE4_PS`），`difftest_contracts/x86/SseDiff.v` 编译通过。
3. QCP 相关发现：(a) `float*` 的 `o0 + x` 在 Inv 里按 `sizeof(float)` 缩放，改用幽灵 `PO` 写字节偏移；(b) Assert/Inv 里的纯 `||` 会让 QCP 报 "every entailment post branch inconsistent"，改用 `xt_strideok(..) == 1`；(c) 无符号循环变量要在 Inv 里写 `0 <= bh`、`0 <= block_width`，因为 entailment 的纯析取支丢掉了堆里的范围事实；(d) auto 桩（`*_proof_auto.v`）全是 `Admitted`，要自己证；(e) 本环境的 `lia` 不处理 `div/mod`（须逐项补 `Z.div_mod`/`mod_pos_bound`，对整个上下文做 `Z.to_euclidean_division_equations` 会慢 30 倍），且不展开非线性乘积（`ring_simplify; reflexivity` 可）；(f) 带 `Print` 输出缓冲：超时的 coqc 不会留下 `time` 输出。
4. 证明状态（SSE，单独编译，非整包）：manual 的 54 条 `*_pure` 内存界 VC 里已测 15 条通过（每条约 20 s）；entail 2_x、3、return_wit_1、5_1（不可行路径）、6_x、4（tile 引理）单条通过；5_x 其余、7（外层不变式保持）、1_x（入口，用 `xt_full_length/bytes`）仍有残余目标；auto 235 条里内存界类与 safety 类约 3/4 通过（`pre_process; entailer!` 每条约 100 s）。整包 32 路并行的批量运行因 CPU 争用与慢战术超时，需先把每条调到分钟级再批量。
5. 通用战术库：`XtAuto.v`（`vc_pure/vc_aux/vc_pt/vc_infeasible`…）、`XtAutoSse.v`、`XtSseTac.v`（`vc_tile/vc_two/vc_three/vc_low/vc_adv/vc_zero/vc_result/vc_main`）：按 goal 文本匹配 `xt_put` 链并套用 `sse_*_g` 引理，不依赖 VC 编号。

仍待办（按依赖顺序）：
A. 监督者：R47 裁定；`manual-rewrites/`（`bh = bh;`）预审与签字；`block_width >= 1`、`block_height >= 1` 两条候选条件的审核（依据见上文；pthreadpool 源码本机缺失）。
B. SSE：entail 7 的 `doz` 两种情形 + `/4` 常数/差分代入、entail 5_x（bh=1/2/3）、entail 1_x（左析取）全部通过；auto 桩批量；两个 strategy 文件已证；把 manual/auto 调到整包 `--jobs 32` 全部 `Qed`。
C. NEON：R47 落地后用真实输出重新生成，写 `XtNeonVc`（tile、`vst1_u8` 低半、`vst1_lane_u32` 的 low/high，T3 任意）与对应战术，重做 B 的流程。
D. 桥接/门禁：`spec.c`（kernel 合同 + 调用）、`proof/bridge/`（两侧合同逐字相等的门禁）、`equivalent` 的证明（`xt_result_related`）、非空见证、调用闭包与 `Print Assumptions`（白名单；不得出现 `addr_of_arrow_field_inv`）、差分测试在 `check.py` 里重跑（含 `block_width=0` 反例的 QEMU 复现）、`ledger.json`、`scan_goal.py` 的 B1 扫描、空目录 `check.py --jobs 32` rc=0。

## [VEKTO-L-候选]：原版 NEON kernel 读取未初始化的 `val[3]`（监督者 11-09 要求单列；不对外报告）

- 位置：`impl/x32-transposec-4x4-aarch64-neon-tbl128.c` 尾部（`if (bh != 0) { ... }`）：声明 `uint8x16x4_t v;` 后只给 `v.val[0]`、`v.val[1]`、`v.val[2]` 赋值（`vld1q_u8`），随后四次 `vqtbl4q_u8(v, vpermK)` 按值传入整个结构体，`v.val[3]` 从未写入。tile 循环里四个分量都赋值，只有尾部有此现象。
- C11 6.3.2.1p2：若一个自动存储期对象的地址从未被取、且未初始化，对它做左值转换的行为未定义。`v` 是这样的对象；按值传递整个 `v` 会读取其全部分量，包括未赋值的 `val[3]`。是否算 UB 取决于对"部分初始化的结构体做整体拷贝"的解释（C11 6.2.6.1p6、DR 338/451 的讨论），所以只标"可能"。
- 实际行为：`vqtbl4q_u8` 的下标表 `pos0..pos3` 在尾部使用的 lane 只引用 `val[0..2]`（存储出去的是低 8 字节：第 0、1 行；`bh & 1` 时存高半的 lane 0：第 2 行），第 3 行（`val[3]`）只出现在 word 3，而 kernel 从不存储 word 3。我们已经在 Coq 里证明被存储的字与 `T3` 无关（`XtLib.XtVec.xt_tbl4_low8`、`xt_tbl4_word`，`XtKernel.xt_word_low/xt_word_high`：`T3` 任意）。差分测试（QEMU aarch64，56413 例，含越界与特殊值）里 A 与 B 逐字节一致，也没有观察到依赖。
- 建模：规则 R47（监督者已批准，W05 在 v1.15 实现）在声明后插入 `qcpo_vindet_u8x16(&v_3);`，库合同为"某个长度 16 的字节列表"（不确定值按任意值建模；该建模假设由监督者报给用户）。
- 结论性质：这是可能的 XNNPACK 代码问题线索（未初始化读取，结果不依赖），**不是**等价性反例。

## C-022（监督者 11-09 裁定）：`block_width >= 1` 且 `block_height >= 1`

- 依据一：`src/configs/transpose-config.c:51` x32 的 `tile_size = 32`（`transpose-nd.c:314-315` 把它写进 `compute[0].tile`）；依据二：`pthreadpool_parallelize_2d_tile_2d(_dynamic)` 给 task 的 tile 为 `min(tile, range - start)`，`start < range` 时至少为 1——这一条来自 pthreadpool 的文档语义，**其源码不在仓库里（`third_party/pthreadpool` 只有 README），我没有读过源码**。XNNPACK 侧：`transpose-nd.c:249-257` 对任一维为 0 的形状直接 `xnn_run_state_skip`，不会调用 ukernel。
- `spec.c` 里将以 `[VEKTO-C-022]` 标记这两个下界；`block_width = 0` 的 9 个差分失败（A、B、原版三方一致，输出依赖越界读到的字节）仍作为"原版在该输入上行为依赖未初始化/越界字节"的记录保留。

## C-024（监督者 11-10 17:10Z 已接受，依据 C11 6.5.6p8）：输入/输出缓冲区的“越过末尾一位”地址可表示，`PI + nin <= UINT64_MAX` 且 `PO + nout <= UINT64_MAX`

- 来源：证明 entail 5_3/5_8（bh=2、3 的尾部步，指针在 4×4 块最后一列再 `+ 2*sizeof(float)`）时，VC 里出现 `o3 + 8 = unsigned_last_nbits(X, 64)`，其中 X 的最大值恰为 `PO + nout`。QCP 对 `float*` 的加法按无界整数处理，不取模；当原前置条件只给出 `PO + nout <= UINT64_MAX + 1` 时，X = 2^64 的取值下左边是 2^64、右边是 0，**这条 VC 在该点是假的**（最小复现：`scratch/real/osse_dev/t17.v`，把 H8 从 `<= 2^64 - 1 + 1` 改成 `<= 2^64 - 1` 后可证，原样不可证）。
- 语义依据：C11 6.5.6p8 要求指针运算（含越过末尾一位）不得溢出，即对象末尾之后的那个地址必须是一个存在的地址值；`PO + nout = 2^64` 意味着该对象的末尾之后没有地址，C 实现不可能给出这样的对象。因此这个条件只排除了物理上不存在的缓冲区位置，不涉及任何可达输入。
- 实施：生成器 `gen_sse.py`/`gen_neon.py` 的 `W64S`（`[VEKTO-C-候选 C-024]` 标记），kernel 合同的 Require 里 `PI + nin <= 18446744073709551615`、`PO + nout <= 18446744073709551615`；`spec.c` 的 `equivalent` 需要带上同样的前置条件并标 `[VEKTO-C-024]`。
- 状态：**已接受**（监督者 11-10 17:10Z；依据 C11 6.5.6p8，任何合法 C 对象的尾后地址都存在且不回绕，不缩小合法输入域）。原先写的是：这是对输入域的收窄（尽管很小），按 L1 流程提交监督者审核；若监督者否决，SSE 的这两条 VC 无法证明，应当把该点列为“QCP 指针模型与 C 语义的差异”而不是等价性反例。（SSE 单元已按此重新生成并重跑 QCP：`scratch/real/osse4/`。）

## 第 5 轮（SSE 证明；包仍未完成）

**结论：未完成。** SSE 侧 manual 的 entail 1_x、2_x、3、5_1/2/5/6/7/9–13、6_x、7、return_wit_1 和大部分 `*_pure` 在 dev 单元上单条通过；entail 4、5_3、5_4、5_8 以及一批 auto VC（31、72_pure、74、75、77(_pure)、78(_pure)、120(_pure)、121、126、127、133）尚未通过；整核 32 路并行运行因内存被杀（见下）还没有成功过。NEON 侧仍在等 R47（v1.15）。以下是本轮的发现（均为 dev 记录，非包内证据）：

1. **C-024（待监督者审核）**：见上一节。`PI + nin <= UINT64_MAX`、`PO + nout <= UINT64_MAX`，因为 QCP 对 `float*` 加法不取模，`PO + nout = 2^64` 时 VC 为假（`osse_dev/t17.v`）。生成器已改，SSE 单元已重新生成并重跑 QCP（`scratch/real/osse4/`，rc=0，符号执行成功）。
2. **库里的真实缺陷（已修，影响全部 VC 的证明速度）**：`vc_euclid` / `vc_collect` / `vc_collect_div` 用 `context [a]` 判断“已收集”，会把嵌在更大项里的原子误判为已收集（例如 `bh` 在 `bh mod 4` 里），导致 Euclid / 乘积 / 除法单调性事实缺失，`lia` 找不到见证后极慢地失败；改为语法成员检查 `vc_notin`。`lia` 不认识 `Z.land`：新增 `vc_landh`（把 `Z.land x 1/2` 改写成 `mod`/`/`）和 `vc_infeasible2`。
3. **证明时间的真正元凶（已修）**：(a) `vc_ok` 对假设里的每个 `xt_ok` 都分情况，4 个指针时分支数 2^k（5_8 的一个目标分出 70 个分支）；新增 `vc_ok_goal` 只对目标里的实例分情况，旧行为作为回退。(b) `vc_side` 先试 `f_equal; vc_pure`，对指针等式会产生不可证目标，`vc_pure` 回退路径指数爆炸；现在只对 `xt_part = xt_part` 目标用 `f_equal`。(c) `lia` 在大上下文里失败极慢：`vc_lia` 不再先试朴素 `lia`，直接加 Euclid / 乘积事实；`vc_geom` 补足最后一列的几何事实（`BW - bw - 4k = 0` 乘以步长，`c < bw` 与 `0 < bw` 时的 `(bw-c-1)*s >= 0`）；`vc_rbw` 把 `BW - 4k` 改写成 `bw`。(d) `Show`/`time` 的输出在 coqc 被超时杀死时会丢失，调试时用单目标 + `timeout` 分段计时。
4. **整核运行被内存杀（OOM，按规则只报告、不降低 `--jobs`）**：32 路 coqc 同时运行时 28 个作业里有 9 个被杀（rc=137），四条长跑的 entail（4、5_3、5_4、5_8）也全部 rc=137；单个 coqc 仅加载 `usse_goal` 就需要 1.1 GB（`/usr/bin/time -v`，`osse_dev/t19.v`）。把被杀的 9 个块以较低并发重跑仍被杀；**单独跑 `man4_1`，在 `prlimit --as=32 GiB` 下 8 分 38 秒后 `Fatal error: out of memory`（最大驻留 31.3 GiB）**，说明至少有一条 VC 的单进程内存就超过监督者允许的 32 GiB 上限，不是并发造成的。正在逐条定位（给 dev 块加了 `idtac "START <vc>"`）。**建议**：这是证明脚本的问题（`lia`/`vc_euclid` 在某条 VC 上内存爆炸），我会先修；如果 32 GiB 仍不够，再向监督者说明理由。
5. auto VC：34、58、70、118 在 osse4 上已通过（`aw_*`）；批量运行里 78、120、126、133 在 `timeout 1200` 内未完成（经单条复跑，耗时 1216 s 即超时，不是 OOM），属“安全/指针界”一类，与 manual 的指针目标同类，已用同一套修复重新计时中。
6. 命令（dev，非最终）：`scratch/real/run_all4.sh <NM> <NA>`（把 manual/auto 切块并行，DEV 模式失败的 VC 打印 `FAILED <名>` 并 `admit`）；`scratch/real/memchunk.sh <块>`（单块 + 峰值内存 + 32 GiB 限制）；`scratch/real/runm4k.sh`（逐目标计时）。最终的整包运行与记录留到所有 VC 通过之后。

## 第 5 轮（续）：SSE 侧全部 VC 的 dev 证明通过；OOM 已查清（2026-11-10 08:32）

**SSE 单元（osse4，严格地址 C-024）：manual 94 条 + auto 235 条，32 路并行 dev 运行 32 个作业全部 rc=0，没有 `FAILED`，没有被杀。** 单作业最大驻留 16.4 GB（entail 5_3 单独一个作业），其余 ≤ 15 GB；整批约 80 分钟。命令：`scratch/real/full32.sh`（4 条重 entail 各一个作业，其余 manual 切 8 块，auto 切 20 块；每个作业 `prlimit --as=32 GiB`、`/usr/bin/time -v`；DEV 模式：失败的 VC 打印 `FAILED <名>` 并 `admit`，所以这是“每条 VC 的战术都能证出”的证据，**不是**最终的 `Qed` 包；最终包要从空目录用 `proof/check.py --jobs 32` 重跑）。

**OOM 的真正原因（不是并发数，也不是 32 路本身）：** 先前的 rc=137 / `Fatal error: out of memory` 来自证明脚本里的指数爆炸，已全部修掉；32 路并发在当前脚本下没有问题。查到的原因：
1. `vc_ok` 对假设中每个 `xt_ok` 分情况（5_8 的一个目标分出 70 个分支）→ `vc_ok_goal` + `vc_ok_rel`；
2. `vc_side` / `vc_list` 对不可证目标跑 `f_equal; vc_pure`，其回退路径指数爆炸 → `f_equal` 只用于非 Z 类型等式；`vc_same` 先走便宜路径，重的放最后；
3. 朴素 `lia` 在大上下文里失败极慢 → `vc_lia` 先试 `vc_lia0`（清空全部命题假设）、`vc_lia1`（只去掉指针/列表假设），最后才是 Euclid / 乘积事实路径；
4. `vc_pt` 在 `bh=3` 时落到整上下文的 `Z.to_euclidean_division_equations` → 新增 `BH mod 4 = bh` 的专用分支；
5. `vc_euclid` / `vc_collect` / `vc_collect_div` 的“已收集”判断用子串匹配（`context [a]`）会漏掉嵌在更大项里的原子 → 语法成员检查 `vc_notin`；`lia` 不认识 `Z.land` → `vc_landh`；最后一列几何事实 `vc_geom` / `vc_rbw`。
6. 一个调试教训：`;` 会把后续战术作用到所有新生成的目标，而分步测试用 `1:` 只作用于第一个，**会把没测的分支漏掉**（5_8 的“30 秒通过”就是只测了 `bw>3` 的一支）。

**C-024 的影响**：不加 C-024 时 entail 5_3/5_8 的指针目标在 `PO + nout = 2^64` 处为假，这两条 VC 无法证明；加上后全部通过。若监督者否决 C-024，需要另一种处理（把此点登记为“QCP 指针模型与 C 语义的差异”）。

**还差什么（按依赖顺序）**：
(a) NEON 侧：等 W05 的 v1.15（R47）；之后重新生成 NEON 单元（生成器已加同样的 C-024 前置条件）、写 NEON 一侧的相位引理与战术、跑 NEON 的 manual/auto；
(b) 把 manual/auto 的 dev 证明变成最终 `Qed`（`gen_manual.py` / `gen_auto.py` 不加 DEV 即可生成；`Qed` 的内核检查可能比 `Admitted` 多用时间和内存，需要整批再测一次）；
(c) 包装配：`spec.c`（`[VEKTO-C-022]`、`[VEKTO-C-024]` 标记）、`proof/bridge/`、`proof/lowered/`、两个 strategy 文件的证明、`proof/check.py`（身份、调用闭包、差分重跑、原版结论复现、Print Assumptions 白名单、非空性见证、补丁 sha256 与重新生成）、`ledger.json`、B1 扫描 `scan_goal.py`；
(d) manual-rewrites 补丁等用户签字（补丁在签字前不进包）。

## 第 5 轮（续 2）：SSE manual 补齐 94/94；NEON 单元用 v1.15 重新生成并通过 QCP 符号执行（2026-11-10）

1. **SSE manual 之前漏了 7 条（已补）**：`doz_return_wit_1/2`、`is_po2_return_wit_1/2/3`、`round_down_po2_return_wit_1`、`round_down_po2_partial_solve_wit_2_pure`（生成器按名字只认 `K.` 前缀的 VC，辅助函数的 VC 被静默跳过）。新增 `coq/XtLib/XtHelpers.v`（`xt_doz_pos/zero`、`xt_ispo2_no/yes`、`Z.land n (-2^k) = n - n mod 2^k` 及 q=2、4 的实例，全部 `Qed`、无公理），`gen_manual.py` 为这 7 条生成证明，`scratch/real/hlp.sh` 编译通过（rc=0，真实 `Qed`）。manual 现在是 94/94（另有 367 条 `*_split_goal_*` 引理是 QCP 的内部拆分，不在 `VC_Correct` 里，包内不需要）。
   之前“32 个 Qed 块全部 rc=0”覆盖的是 87+235 条，不含这 7 条；以上补丁后整批需要在最终包里再跑一次。
2. **NEON：v1.15 已在仓库（`TOOLS-115-READY.md`）**。`rvv_ptr_lower.py` sha256 `93fa15c9…edaf7`、`config-neon-xc.json` sha256 `df022550…fab7`（与仓库一致）。命令：`scratch/real/tool115_neon.sh`（`gcc -E -P -CC -nostdinc -I shim/include -I impl` 预处理后的 `scratch/real/neon/unit-neon.i`，`--isa neon --preprocessed --config config-neon-xc.json --entry xnn_x32_transposec_ukernel__4x4_aarch64_neon_tbl128`）：**OK，94 处重写，0 拒绝**，相对 v1.14 的输出只多出一行 `qcpo_vindet_u8x16(&v_3);`（R47）。输出 `scratch/real/neon15/tool/`。
3. **NEON 单元**：`scratch/real/gen_neon15.sh`（`gen_neon.py` 在工具输出上加注解，`MANUAL=1` 插入已预审的 `bh = bh;`，仅 dev；包内由补丁在用户签字后加）→ `uneon.c`；`qcp_neon15.sh oneon4`：**QCP 符号执行成功（rc=0）**，产出 manual 94 条（不含 split_goal）、auto 523 条（safety 354、partial_solve 163 等；SSE 是 235 条）。R47 的 `qcpo_vindet_u8x16` 合同在 `contracts/neon/neon_xc.h`（“取任意值”的建模假设，需要在 ledger 登记；`[VEKTO-L-候选]` 一节已写明）。
4. **NEON 的 strategy 文件**：`scratch/real/strat_neon_gen.sh`（`StrategyCheck -slp slp_neon XtP slp_neon/xt_neon.strategies`）生成 goal / proof / check 桩；四条策略与 SSE 的一样，证明直接复用 SSE 的 4 条（`xt_sse_`→`xt_neon_`）。`scratch/real/buildn.sh` 编译它们和 NEON 的 `uneon_goal.v`。
5. **NEON 证明还没开始**：需要 NEON 一侧的生成器（`gen_manual.py` / `gen_auto.py` 现在写死了 SSE 的 VC 名字前缀、`vc_heap_sse`、`XtSseVc` 等）、NEON 的相位引理（tile、`vst1_u8` 低 8 字节、`vst1_lane_u32` 低/高通道且 T3 任意）和战术（`XtAutoNeon`/`XtNeonTac`，复用 `XtAuto` 的通用部分）。auto VC 数量是 SSE 的两倍多（safety 354 条），所以先做 safety 类的通用战术，再做 manual 的 entail。


## 监督者裁定（11-10 17:10Z）

1. **C-024（原 C-023，已被 vtanh 占用，本报告和生成器已改名）：接受。** 前提 `PI + nin <= UINT64_MAX`、`PO + nout <= UINT64_MAX`。依据 C11 6.5.6p8：指针运算可以指向数组尾后一位且必须有定义，因此任何合法的 C 对象的尾后地址都存在、不回绕；这一条不缩小 C 的合法输入域，只是把“QCP 的 `float*` 加法不回绕”这一模型事实写明。`spec.c` 的 `equivalent` 前置条件里标 `[VEKTO-C-024]`。
2. **`bh = bh;` 补丁用户已签字（2026-11-09 20:40Z，`SUPERVISOR-NOTICE-patch-signed.md`）**：补丁 `manual-rewrites/01-neon-bh-selfassign.patch` sha256 `7d07420c6fa54ba07adb3aec11e2ba3ebf06493abc7c80dd1607a198802fbe1b`，`02-sse-bh-selfassign.patch` sha256 `b2ba998c8c0f248aa2ca142308519e0d1aac0a1468230082579949b401179567`，说明文件 `manual-rewrites/01-02-bh-selfassign.md`；改任何地方都要重新签字。进包时登记在 `ledger.json` 的 `manual_rewrites`；`check.py` 从工具输出重新生成单元、应用补丁并校验 sha256。**可信基：被证程序 = 规则工具输出 + 这两条已签字的自赋值。**

## 第 5 轮（续 3）：合同形式改为 `xt_strideok`（无纯 `||`）+ 入口 Assert；等价单元 `equivalent` 通过 QCP 并有证明

1. **问题**：内核合同 Require 里 XNNPACK 两条 assert 写成纯析取 `(BW == 1 || 4*BH <= OS) && ...` 时，`equivalent` 无法调用内核。QCP 对被调函数 Require 里的纯 `||` 只证第一个析取支（`partial_solve_wit_2_pure` 的目标是 `heap |-- block_height_pre <= 1`，在 `4*BW <= IS` 这一支里不可证），并且调用方分情况得到的 `BH == 1` 只代入被调方的堆大小，造成堆匹配失败。试过 `<= 1` 写法（能过符号执行，但 VC 仍是假的）和 `xt_strideok` 写法（符号执行在 `qcp_assert` 处因无法驳斥不可达路径而致命错误）。
2. **做法（只改注解，不改代码）**：`gen_sse.py` / `gen_neon.py` 的合同 Require 用 `xt_strideok(BW,BH,OS) == 1 && xt_strideok(BH,BW,IS) == 1`，堆谓词放在幽灵地址（`UCharArray::full(PI, ...)`，`input == PI`）；在第一条 `qcp_assert` 之前加一条入口 `Assert`（`a_entry0`：重述 Require 并带上析取形式 `(BW <= 1 || 4*BH <= OS) && (BH <= 1 || 4*BW <= IS)`），让 QCP 能判定两条 assert。这条 Assert 多出一条 manual VC（`xt_strideok_iff`/`xt_strideok_intro`）。三个单元（SSE、NEON、等价）都通过 QCP 符号执行（rc=0）：`osse6`（manual 95 + auto 235）、`oneon6`（95 + 331）、`equiv/o`（5 条 VC）。`xt_strideok w h s = 1 ⇔ w = 1 ∨ 4h ≤ s`（`XtLib.XtAuto.xt_strideok_iff/_intro`）；`spec.c` 的输入域也用这个形式，注释里写明。
3. **等价单元**：`scratch/real/gen_equiv.py` 从 `spec.c` 里逐字取 `equivalent`，并从两个已注解内核单元里取出各自的签名和合同文本，生成只含声明（无函数体）的 `equiv/equiv.c`；因此被调内核的合同与证明内核函数体时用的合同逐字相同（门禁要求）。`QCP`：rc=0，5 条 VC（`return_wit_1`、`partial_solve_wit_1/2` 及其 `_pure`），没有分情况。证明：`return_wit` 用 `xt_result_related`（两个输出缓冲区的最终内容相关，不论两者的初始内容）；其余是线性事实。`scratch/real/equiv/run_dev.sh`：dev 编译 manual 和 auto，全部通过（无 FAILED，峰值 1 GB）。
4. **NEON 一侧**：新增 `XtNeonVec.v`、`XtNeonKernel.v`（相位引理 `neon_tile_g`、`neon_tail2_g`、`neon_low_g`、`neon_high_g`：`vqtbl4q_u8` 的字节 = `xt_cv` 逐点值；尾部第四个表寄存器 `V`（R47，任意）不影响任何被写字节；`vst1_u8`、`vst1_lane_u32` 的低/高半）、`XtAutoNeon.v`、`XtNeonTac.v`（`vc_main_n`、`vc_list_n`）；`gen_manual.py` / `gen_auto.py` 用 `ISA=neon` 切换。第一次 NEON dev 批（旧合同、`oneon4`）：23/32 个作业 rc=0，其余 9 个编译期缺 `vc_emp`（已修：`XtNeonTac` 现在 `Require Export XtSseTac`）；4 条重 entail 通过（峰值 17 GB）；`entail_wit_1_1/1_8/1_9` 在旧合同下 FAILED（新合同下 entail 1_x 的形状变了，需重跑）。需要在新合同的单元 `oneon6` 上重跑整批。
5. **还差**：`osse6` / `oneon6` 的整批 dev（`scratch/real/full32x.sh sse osse6 ccq6_sse.sh s6` 和 `... neon oneon6 ccq6_neon.sh n6`，各 32 个作业，约 20–80 分钟）→ 真实 `Qed` → 包装配（`proof/check.py`、`ledger.json`、门禁、B1 扫描、差分重跑）。

## 第 6 轮（进行中）：包骨架 `proof/check.py`，最终合同形式，两个内核单元的整批验证

1. **合同形式的最终版**（`gen_sse.py` / `gen_neon.py`）：Require 用 `xt_strideok(BW,BH,OS) == 1 && xt_strideok(BH,BW,IS) == 1`，堆谓词在幽灵地址 `PI/PO`；内核体里第一条 `qcp_assert` 之前有入口 `Assert`（`a_entry0`：重述 Require，并带上析取形式 `(BW <= 1 || 4*BH <= OS) && (BH <= 1 || 4*BW <= IS)` 和两个步长的范围事实）。这条 Assert 让 VC 编号整体后移一位（新的 `entail_wit_1` 是 Require → A0；原来的 `1_x` 变成 `2_x`，原 `2_x` 变成 `3_x`，……）；`gen_manual.py` 按名字分派，已更新（`entail_wit_1`：`xt_strideok_iff` + `Left/Right` 选析取支；`entail_wit_2_x`：纯事实 + `xt_full_length/bytes`；NEON 的 `3_x` 需要新的 `vc_ldself`：`neon_ld16 (xt_pos k) (&posk + 0*sizeof(UCHAR) + (-&posk)*sizeof(UCHAR)) = xt_pos k`）。SSE 整批（`osse7`，32 个作业，全部 rc=0）：只有 `entail_wit_6_3`、`6_8` 报告 FAILED（逐条定位中）；NEON 整批（`oneon7`）进行中。
2. **包骨架**（`proof/`）：`check.py`（门禁 identity / lowering / units / qcp / coq / final_check / print_assumptions / witness / call_closure / difftest；无 `--update*` 选项；`status.json` 记录完整命令行；`--gates` 只用于开发，部分运行返回 rc=3）、`lib/{common,units,coqrun,witness,dtest,scan_goal}.py`、`gen/`（注解生成器 + 证明生成器 + `gen_equiv.py`）、`lowered/`（规则工具 v1.15.0 输出）、`coq/{XtLib,VektoSpec}`、`strategies/{sse,neon}`、`bridge/{contracts.json,README.md}`、`witness/NonEmpty.v`（4×4、步长 16、三个 64 字节数组的具体实例）、`assumptions-allowlist.txt`（监督者标准白名单）、`ledger.json`（`scratch/real/mkledger.py` 生成，check.py 只读不改）。
3. **已在新目录里逐项跑通的门禁**：`identity`（`impl/` = XNNPACK `867d5a34` 的原文件；规则工具 `rvv_ptr_lower.py` sha256 `93fa15c9…edaf7`、`config-neon-xc.json` sha256 `df022550…fab7`、`config.json` 均钉住）、`lowering`（gcc -E + 规则工具重新生成，与 `proof/lowered` 逐字节相同）、`units`（已签字补丁 sha256 校验 → 注解单元：函数体 token 与补丁后的工具输出逐一相同，只增加注释 → 等价单元 `equiv.c` = `spec.c::equivalent` 原文 + 两个内核合同；合同的函数名、签名、文本在“内核单元里证明的定义”“equiv.c 里的声明”“`proof/bridge/contracts.json`”三处逐字相同（只做空白归一）；包里生成的注解单元与开发用的单元逐字节相同）、`qcp`（三个单元的 QCP 符号执行 rc=0 + 两个 `StrategyCheck` + B1 扫描：`proof/lib/scan_goal.py proof_goal.v ...` → `TOTAL: 1427 VCs, 12798 LHS atoms examined, 0 VCs with duplicate-address LHS in 3 files`）。
4. **证明块的生成与聚合**（`coqrun.generate_proofs`）：每个内核单元 4 条重 entail 各一个块 + 其余 manual 8 块 + auto 20 块，等价单元各 1 块；块文件是真实 `Qed`（不带 DEV）；聚合模块 `*_proof_auto.v / *_proof_manual.v` 替换 QCP 的桩：`Definition proof_of_X : X := 块.proof_of_X`，并断言 `VC_Correct` 的每个字段恰好由一个块定义。`final_check` 为每个单元生成 `Module Checked_<单元> : <单元>_goal.VC_Correct`（`Include` 策略证明 + auto + manual），对每个字段做 `Print Assumptions`（白名单，`addr_of_arrow_field_inv` 禁用）。
5. **差分重跑**：合同库差分（NEON：`zig cc` aarch64 + qemu-aarch64；SSE：gcc 原生）会在每次运行里重新编译、重新运行、**重新生成 Coq 数据文件并用刚编好的 XtLib 编译**；内核级差分（`difftest/dt.c`，原版 NEON / SSE，O0/O2，断言开/关）重跑并核对：NEON 与 SSE 逐例输出相同；失败的用例只能是 C-022 之外的 `D`（`block_width` 或 `block_height` 为 0）段，数字记在 `ledger.json::difftest_expected`。
6. **两个内核单元的整批 dev 结果（最终合同、`osse7` / `oneon7`，每批 32 个作业，每个 `prlimit --as=32 GiB`，全部 rc=0、无 OOM）**：SSE 只有 `entail_wit_6_3`、`6_8` 报 FAILED；NEON 除这两条外还有 `entail_wit_3_1..3_4`。`3_x`（NEON）的原因是 `neon_ld16 (xt_pos k) (&posk + 0*sizeof(UCHAR) + (-&posk)*sizeof(UCHAR)) = xt_pos k` 没有战术，已加 `vc_ldself` 并单独复测通过。`6_3`/`6_8` 是 dev 批的单引理 1200 s 超时（批里同时有 32 个作业）：单独跑 `entail_wit_6_3`（SSE）用 9 分 39 秒、峰值 16.4 GB，通过；逐目标计时：7 个目标都通过，最慢的是列表目标 410 s。真实包里不设单引理超时（只有 coqc 的 7200 s）。峰值内存 ≤ 16.6 GB（`n7_m6`）。

## 第 7 轮：包装配完成，整包 `check.py` 从空目录一次通过（rc=0）

### 结论

**完成（待监督者复检）：** `python3 proof/check.py --jobs 32 --run-dir <不存在的新目录>` 在 `scratch/real/run_full1/` 得到 rc=0；十个门禁（identity、lowering、units、qcp、coq、final_check、print_assumptions、witness、call_closure、difftest）全部 pass。NEON tbl128 的 `xnn_x32_transposec_ukernel__4x4_aarch64_neon_tbl128` 与 SSE 的 `xnn_x32_transposec_ukernel__4x4_sse` 在输入域（C-022、C-024、XNN_OOB_READS 可读前提、C-018 类不相交、XNNPACK 的两条 assert）内，输出缓冲区内容满足 `outputs_related`（每个内核的最终输出缓冲区 = `xt_result(输入, 该缓冲区的初始内容, …)`：被写的字节只由输入决定，未写的填充字节保持各自的初始内容；`outputs_related` 比较的就是被写字节，两个缓冲区的初始内容可以不同）。**没有发现反例**；原版 NEON 读取未初始化 `val[3]` 的问题仍在 `[VEKTO-L-候选]` 一节（对本结论无影响，R47 把它建模为任意值，且被证明不影响任何被写字节）。

### 最终命令、退出码、目录、日志

- 命令（工作目录 `work/`）：`python3 proof/check.py --jobs 32 --run-dir /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w26-e3-transposec/work/scratch/real/run_full1`；包装脚本 `scratch/real/run_full_bg.sh run_full1`（先跑 `scratch/real/mkledger.py` 刷新 `ledger.json`，再 `timeout 7200` 跑上面的命令）。**rc=0**，`status.json` 里的 `command` 是 `['proof/check.py','--jobs','32','--run-dir',…]`，没有任何 `--update*`、`--gates`、`--units`。
- 运行目录 `scratch/real/run_full1/`：`status.json`（各门禁结果与耗时）、`logs/coq/*.log`（107 个 coqc 日志）、`logs/scan_goal.log`、`qcp/`、`coq/`、`difftest/`。总日志 `logs/run_full1.log`。
- 耗时（墙钟）：2026-11-10 13:06:12 → 14:22:28，共 76 分钟：identity 0 s、lowering 1 s、units 0 s、qcp 473 s、coq 3554 s（102 个文件，最慢 `usse_m1.v` 2537 s、`uneon_m1.v` 2420 s、`usse_m6.v` 2186 s，均远低于 7200 s）、final_check 258 s、print_assumptions 0 s、witness 6 s、call_closure 0 s、difftest 283 s。每个 coqc 在 `prlimit --as=32 GiB` + `timeout 7200` 下运行，**没有 OOM**（任何 rc=137 都会使门禁失败）。
- 监督者复跑：命令同上，换一个新的空目录即可；预计 80 分钟左右，不需要超过 2 小时的调用；不要在同一个 run-dir 上并行启动两个运行（本轮中间有过这个错误，见“重试”）。

### 各门禁实际检查了什么（均来自 status.json）

1. **identity**：`impl/` 两个文件 sha256 = XNNPACK `867d5a34` 原文件（`87c1e134…52e8` NEON，`c0642bb0…0a67` SSE）；规则工具 `tools/rvv_ptr_lower/rvv_ptr_lower.py`（v1.15.0，sha256 `93fa15c9…edaf7`）、`config.json`（`40a20251…ab69`）、`config-neon-xc.json`（`df022550…fab7`）逐字节钉住（用的是仓库里批准的版本）；shim、`proof/lowered`、`proof/coq/XtLib`、`proof/strategies` 的树哈希钉住。
2. **lowering**：`gcc -E -P -CC -nostdinc` 预处理 → 工具（NEON：`--isa neon --preprocessed --config config-neon-xc.json`）重新生成，与 `proof/lowered/` 逐字节相同。
3. **units**：应用两条已签字补丁（sha256 校验）→ 加注解（函数体 token 与补丁后的工具输出逐一相同，只增加注释）→ 生成等价单元 `equiv.c`（`spec.c::equivalent` 原文 + 两个内核合同的声明）→ 合同文本检查：**内核单元里证明的合同、`equiv.c` 里的声明、`proof/bridge/contracts.json` 三处的函数名、签名、合同文本逐字相同（仅空白归一）**。
4. **qcp**：三个单元 QCP 符号执行 rc=0（SSE 330 条、NEON 426 条、等价 5 条 VC）+ 两个 `StrategyCheck` + **B1 扫描**（见下）。
5. **coq / final_check**：生成块文件（真实 `Qed`，无 `Admitted`；生成的 coq 目录里 grep `Admitted|admit.|Axiom ` 无命中），聚合 QCP 桩，对每个单元编译 `Module Checked_<unit> : <unit>_goal.VC_Correct`（`Include` 策略证明 + auto + manual）。
6. **print_assumptions**：769 条证明义务（SSE + NEON + 等价）逐条 `Print Assumptions`，只出现白名单里的公理：`CNotation.{LE_arrow_field_congr,RE_addr_of_congr,eval_addr_expr,eval_addr_expr_congr,rvalue_expr_equiv,sizeof_{alias,enum,struct,union}_type}`、`SeparationLogic.Snaive_C_Rules64.eval_addr`、`Classical_Prop.classic`、`FunctionalExtensionality.functional_extensionality_dep`、`PropExtensionality.propositional_extensionality`。**`addr_of_arrow_field_inv` 没有出现**；也没有 `Hsz`、`addr_of_arrow_field`、`sig_not_dec` 等白名单里更多的项。
7. **witness**：从 QCP 目标 `equivalent_partial_solve_wit_1_pure` 里**自动抽出**前置条件，编译 `proof/witness/NonEmpty.v`（bw=bh=4，步长 16，三个 64 字节数组，输入 [16,80)、NEON 输出 [80,144)、SSE 输出 [144,208)，字节内容 0）。`Print Assumptions` 只含白名单公理。
8. **call_closure**：SSE 的闭包 = `doz`、`is_po2`、`round_down_po2`、内核本体（都有 QCP VC，即有证明）；库调用 = `qcp_assert` 及 9 个 `qcpo__mm_*`；NEON 的闭包 = 同样三个辅助函数 + 内核；库调用 = `qcp_assert` + `qcpo_v*`（含 R47 的 `qcpo_vindet_u8x16`）；所有库调用的声明与 `contracts/{neon,x86}/*_xc.h` 里的合同文本一致；`equivalent` 恰好调用这两个内核。
9. **difftest**（每次运行重跑）：(a) 合同库：NEON 4400 例（`zig cc` aarch64 + qemu-aarch64）、SSE 6501 例（gcc -msse2，原生）；每次重新编译 harness、重新运行、**重新生成 `NeonDiff.v`/`SseDiff.v` 并用本次刚编好的 XtLib 编译**（数据文件的 sha256 记入 status.json）；(b) 内核级：原版 NEON（zig + qemu-aarch64）与原版 SSE（gcc）在 O0/O2、有/无 assert 下共 56413/56541 例，NEON 与 SSE 输出逐例相同，失败的 9 例全部落在 `D` 段（`block_width` 或 `block_height` 为 0，即 C-022 排除的输入），数字与 `ledger.json::difftest_expected` 比对。

### B1 扫描（QCP 按值结构体缺陷）

命令（由 check.py 在每次运行里执行并记入 status.json）：`python3 proof/lib/scan_goal.py <run>/qcp/sse/usse_goal.v <run>/qcp/neon/uneon_goal.v <run>/qcp/equiv/equiv_goal.v`（`proof/lib/scan_goal.py` 是 W18 `scan_goal.py` 的逐字拷贝，sha256 钉在 ledger 里）。结果：`TOTAL: 1427 VCs, 12798 LHS atoms examined, 0 VCs with duplicate-address LHS in 3 files`。本包没有按值结构体实参；NEON 单元按监督者要求走 `--preprocessed` + `config-neon-xc.json`（X-C 出参/指针形参），所以不触发 B1。

### 可信基

被证程序 = 规则工具 v1.15.0（仓库批准版本，sha256 已钉）对预处理后的原版源码的输出 + 两条**用户已签字**的 `bh = bh;` 自赋值补丁（`manual-rewrites/01-neon-bh-selfassign.patch` sha256 `7d07420c6fa54ba07adb3aec11e2ba3ebf06493abc7c80dd1607a198802fbe1b`，`02-sse-bh-selfassign.patch` sha256 `b2ba998c8c0f248aa2ca142308519e0d1aac0a1468230082579949b401179567`，说明 `manual-rewrites/01-02-bh-selfassign.md` sha256 `452248cd…a9ca`；签字：用户 2026-11-09 20:40Z，见 `SUPERVISOR-NOTICE-patch-signed.md`；已登记在 `ledger.json::manual_rewrites`；改任何地方都要重新签字）。注解（QCP 的 Require/Ensure/Assert）只增加注释，token 一致性由 units 门禁检查。另外：QCP 公理（白名单）、R47 的“未初始化向量 = 任意值”建模假设、内核合同库（`contracts/*`）的忠实性只有差分测试证据（不是证明）。

### 输入域与前提（`spec.c::equivalent` 的 Require，同时是两个内核合同的 Require）

- `[VEKTO-C-022]` `block_width >= 1 && block_height >= 1`（监督者 11-09 裁定）。
- `[VEKTO-C-024]` `PI + nin <= UINT64_MAX`、`PO + nout <= UINT64_MAX`（输入和两个输出各一条）。**监督者 11-10 17:10Z 已接受**。依据 C11 6.5.6p8：指针运算可以指向数组尾后一位且该地址必须有定义，因此任何合法 C 对象的尾后地址都存在、不回绕；它不缩小 C 的合法输入域，只是写明 QCP 的 `float*`/`unsigned char*` 加法不取模这一模型事实。最小复现：`scratch/real/osse_dev/t17.v`。
- XNNPACK 的两条 assert（`block_width == 1 || 4*block_height <= output_stride`，`block_height == 1 || 4*block_width <= input_stride`），写成不透明的 `xt_strideok(...) == 1`（`xt_strideok_iff` 证明它等价于原 `||` 形式，入口 Assert 重述 `||` 形式）；这是为了绕开 QCP 对被调函数 Require 里纯 `||` 只证第一个析取支的缺陷（见“第 5 轮（续 3）”）。
- 输入缓冲区可读 `nin = (bh-1)*is + 16*ceil(bw/4)` 字节：两个内核都标 `XNN_OOB_READS`（`XNN_EXTRA_BYTES = 16`，`ukernel` 最后一列组可能多读至 16 字节边界）。**需要监督者给这条前提一个条件编号**（`spec.c` 里目前写作 `[VEKTO-C-候选 XNN_OOB_READS]`，与 C-015/C-020/C-021 同类）。
- C-018 类：输入与两个输出缓冲区两两不相交（分离合取）；原地调用不在覆盖范围内。
- 环境前提（`ledger.json::environment`）：NEON：AArch64 小端，内核只搬运数据（`vld1q/vqtbl4q/vst1`），无浮点运算，FPCR 无关；SSE：x86-64 SSE2，只搬运数据，MXCSR 无关；QCP 2.1.4，`--arch=64 --endian=little --no-float-finite-vc --no-exec-info`，Coq 8.20.1。

### 修改清单

- **规则工具输出**：`proof/lowered/{neon,sse}/`（v1.15.0 的输出：R39 do-while(0)、R44 元组标量化、R47 未初始化向量、X-C 形式；NEON 是 shim 预处理单元）。
- **人工补丁**：上述两条 `bh = bh;`（已签字）。无其他。
- **新增条件**：C-022（已登记）、C-024（已接受）、XNN_OOB_READS（待给编号）。没有缩小输入域的其他条件，没有放宽观察关系：`outputs_related`（`spec/observation.v::xt_related`）= 两个缓冲区等长，且在每个被写的字节（第 j 列、`j < block_width` 且 `r/4 < block_height`）上相等；4*block_height 到输出步长之间的填充字节内核从不写，不参与比较（它们保持调用前的内容，两个缓冲区调用前的内容可以不同）。
- **新增 shim / 合同库**：`shim/include*`（预处理用的头，sha256 树哈希钉住）；`contracts/neon/neon_xc.h`、`contracts/x86/sse_xc.h`（共享 intrinsic 合同库，函数式合同，具名 Coq 函数 `neon_ld16/tbl4/get_low/get_high/reint_u32_u8/lane_bytes`、`sse_*`；无 C 函数体）。`_MM_TRANSPOSE4_PS` 用 clang 20.1.2 `xmmintrin.h:3157` 的定义展开后由工具处理。
- **Coq**：`proof/coq/XtLib/*`（22 个文件：几何 `xt_*`、模型、自动化、战术）、`proof/coq/VektoSpec/Observation.v`；全部无 `Admitted`/`Axiom`/`Parameter`。

### 本轮重试与修过的问题

1. `Scheduler._requires` 把相邻的两条 `Require` 合并，导致依赖顺序错（`XtHelpers.v` 找不到 `XtLib.XtBase`）：已改成逐 token 的正则并单测。
2. witness 头里 `Local Open Scope sac` 写在 `Import Snaive_C_Rules64` 之前，报 `Scope sac is not declared`：调整次序（与 QCP goal 文件一致）。
3. 开发时在同一个 run-dir 上先后启动了多个 `chk_dev.sh`（沙箱里 `pgrep/ps` 看不到别的调用的进程，误以为上一个已结束），互相 `rm -rf`，产生了假的 `FileNotFoundError` / `cannot read back staged output`；已停掉多余任务，改为每次一个独立 run-dir（`run_cd2`、`run_full1`），问题消失。这不是包的缺陷，但提醒：**一个 run-dir 只能有一个 check.py**。
4. 开发期的单引理 `timeout 1200` 曾使 `entail_wit_6_3/6_8` 误报 FAILED；包里不设单引理超时（只有 coqc 的 7200 s），这两条各约 10 分钟。

### 发现的问题与下一步

- QCP 缺陷：(i) 被调函数 Require 里的纯 `||` 只证第一个析取支且调用方分情况后堆匹配失败（已有 workaround：`xt_strideok` + 入口 Assert + 幽灵地址堆谓词；建议在 QCP 缺陷表里登记，最小复现在 `scratch/real/` 的 `osse6`/`equiv/o` 与第 5 轮（续 3）里）；(ii) QCP 的 `float*`/`unsigned char*` 加法不取模，导致 C-024 需要写明。
- bug 线索：原版 NEON kernel 在尾部（`bh` 非 4 的倍数）读取未初始化的 `val[3]`，见 `[VEKTO-L-候选]`；不影响被写字节。
- 请监督者：(1) 给 `XNN_OOB_READS` 前提分配条件编号并回填 `spec.c` / `ledger.json`（改动会使 `spec.c` 的 sha256 变化，需要重新 `mkledger.py` 并重跑 check.py；只改注释不影响证明）；(2) 复检（命令见上）；(3) 之后可以把包拷到仓库。
