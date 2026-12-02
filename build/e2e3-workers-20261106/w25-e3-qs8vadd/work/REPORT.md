# W25 / E3-26：qs8-vadd-minmax NEON ld64 u32 与 AVX2 mul32 ld64 u16 的整核等价

## pkg-v2：按监督者 11-10 22:45Z 要求补齐门禁最低要求（本轮新增，放在最前面）

**结论：** `work/pkg-v2/` 里补齐了四项门禁（status.json、差分测试重跑、原版反例复现、合同逐字比较加变异检查），证明本身一个字未改。部分运行已通过并已用变异验证门禁有效；**完整运行（约 3.6 小时）还没有跑，命令交给监督者**。所以 pkg-v2 现在不能算“完整通过”；上一版（`work/proof/check.py`，`runs/final1`，rc=0）仍是已完成的完整运行。

**完整运行命令（监督者执行，空目录）：**
```
cd /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w25-e3-qs8vadd/work/pkg-v2
python3 proof/check.py --jobs 32 --workdir <空目录>      # 结束后读 <空目录>/status.json：passed=true, partial=false, rc=0
```
预计时间约 3.6 小时（NEON 整核 QCP 约 9500 s 是主体；新增的 G12 重跑约 20 分钟，与引理层编译并行）。

### 四项改动

1. **第 4 条：`status.json`。** 每次运行在 workdir 写 `status.json`：完整命令行（`command_line`、`argv`、cwd）、每个门禁的状态和信息、`expected_gates`/`missing_gates`/`failing_gates`、`passed`、`partial`（及原因）、`rc`、ledger 与 check.py 的 sha256、各单元 QCP 用时。运行开始时先写一份 `finished:false` 的，被杀掉也不会留下 passed=true。`--only`、`--stop-before-qcp` 属于部分运行：`partial=true`，`passed=false`，退出码 4（有门禁失败时为 3），绝不是 0。没有任何 `--update*` 开关（argparse 关了缩写，未知参数 rc=2）；check.py 不改包文件、期望值或 ledger。完整运行要求 14 个门禁（G1–G14）都在且 PASS 才是 rc=0。
2. **第 2 条：差分测试真的重跑（G12）。** `contracts/difftest/run.py` 加了 `--outdir`：在 workdir 里由 `gen.py` **重新生成** C harness 和 68 个 Coq 数据文件 `D_*.v`，重新编译 LaneBase/AvxLists/NeonLists（不用旧 .vo；旧流程曾依赖原目录里的 .vo），宿主 gcc（AVX2，-O0/-O1）和 zig+qemu-aarch64（NEON）运行真指令，coqc 计算具名函数，每个函数 60000 例。门禁要求：68 个函数全部 ok、coq 与硬件哈希和包内 `result.json` 逐项相等、重新生成的 71 个文件（68 个 D、两个 C harness、funcs.json）的 sha256 与 ledger 的 `generated_sha256` 相等。`contracts/difftest/gen/`（旧的预生成文件）已从包里删除。本机试跑：68 函数 0 不一致，1220 s（系统负载 200 左右）。第 6 条（有 C 函数体的辅助函数）：G7 禁止库里出现函数体，本包的库全是只有原型和合同的 intrinsic，没有此类辅助函数。
3. **第 3 条：原版反例由门禁实际跑出来（G13）。** 新增 `difftest/cexlib.py`（构建与运行）、`difftest/cex-expected.json`、`difftest/mk_cex_expected.py`（一次性生成器，不被 check.py 调用）。门禁从 `impl/` 的**原版**源码编译：AVX2 用 gcc -O0/-O2/-O3 在本机运行，NEON 用 zig cc（clang）-O0/-O2 在 qemu-aarch64 下运行，共 5 个构建；对 `cex.json` 的 7 条记录各自 dump 全部输出字节（65536 个 (a,b) 对加 16 个大批量），比较：(a) 各优化级输出一致；(b) 两侧输出的 sha256 与 `cex-expected.json` 相等；(c) 第一个不同元素与较早独立写下的 `cex.json` 相等；(d) 用独立的 Python 分类函数确认：凡是两侧不同的记录必在初始化像之外，对照组（像内）两侧完全相同。本机结果：7 条中 4 条不同（|multiplier|>2^21、bias 无舍入项、bias=0、shift=0），3 条相同。期望值的生成方式见 `mk_cex_expected.py`：生成时断言复现出的 first_diff 等于 `cex.json`，所以期望不是循环的。qemu 7.2 偶发崩溃时最多重试 3 次并记入信息。
4. **第 1 条：合同逐字比较，加变异检查（G7 + G14）。**
   - 原来的比较有缺口：旧 `contract_of` 只比较括号之后的 `/*@ ... */` 文本，**没有**带上返回类型、函数名、形参表。现在 `kernel_decl` 取整条声明 `(返回类型, 函数名, 形参表, 合同文本)`，只把空白归一化，其余必须逐字相等；每个被调 kernel 在等价单元里的声明必须与它自己被证明时的单元里的声明完全相同；声明不是恰好出现一次也算失败。
   - G14 `gate-selftest`：对门禁函数本身做变异检查，基线先要干净（否则不算数），然后 38 个变异必须全部被发现：两个 kernel 各自的合同一个字符、形参类型、形参名、函数名、返回类型（等价单元一侧和 kernel 单元一侧各一次）、调用闭包（未知被调函数、库里带函数体、库里出现 False，NEON 和 AVX 各一次）、合同库文件一个字节、差分测试结果（coq 哈希、硬件哈希、ok 标志、少一个函数、N、重新生成文件的哈希）、反例期望（两侧输出哈希、反例消失、一个输出字节、像内出现差异）。另有 2 个只改空白的变化必须被接受。本机结果：`38 mutations detected, 2 whitespace-only changes accepted, baselines clean`。
   - 端到端变异演示（`scratch/mutdemo.py`，结果 `logs/mutdemo.json`）：复制 pkg-v2，改一个字符，用真的 `proof/check.py --only static,closure` 跑，必须失败：
     | 变异 | 结果 |
     |---|---|
     | `mk_equiv_unit.py` 里被调 kernel 的形参 `const` 去掉（重新钉住 ledger，使 G3 不先拦） | rc=3，G7 失败（形参表不同） |
     | 同一文件里 NEON 被调合同 `0 < batch` 改成 `1 < batch`（重新钉住 ledger） | rc=3，G7 失败（合同不同） |
     | `contracts/neon/qcpo_neon.h` 改一个字符（不重新钉住） | rc=3，G3、G6 失败 |
     | 原版 NEON 源码改一个字符（不重新钉住） | rc=3，G1 失败（G2 的规则工具也拒绝） |

### 部分运行结果（都是 partial=true，passed=false，rc=4；不能当完整通过）

| 运行 | 命令参数 | 结果 |
|---|---|---|
| `runs/p1` | `--only static,cex,closure` | G1 G2 G3 G6 G7 G13 PASS，rc=4 |
| `runs/p2` | `--only selftest`（ledger 里还没有 generated_sha256 时） | G14 **FAIL**（基线不干净：`ledger has no generated_sha256`），rc=3；证明基线检查不是空的 |
| `runs/p3` | `--only static,lane,difftest,cex,selftest` | G1 G2 G3 G4 G5 G6 G7 G11 G12 G13 G14 全部 PASS，1221 s，rc=4，缺 G8 G9 G10 |
| `runs/p4` | `--only avx,equiv` | G1–G7 G8 G9 G10 G11 PASS（AVX QCP 562 s、equiv 2 s；208+5 个 VC 全部 Qed；B1 扫描 avx 234 VC、equiv 36 VC，0 个重复地址 LHS），826 s，rc=4，缺 G12 G13 G14。用来验证重构后的单元流水线（`spec.c` 注释改动后 equiv 单元仍证明通过） |

日志在 `logs/p1.log`、`logs/p3.log`、`logs/p4.log`，状态在各 `runs/p*/status.json`。重新钉住 ledger 用 `scratch/rec_ledger_v2.py`（不属于检查流程）。

### 需要监督者注意的发现

5. **C2/C-028 的 shift 范围比证据所需更严。** 上一轮的 REPORT 和 `spec.c` 注释写“shift<12、shift>30 有单项反例”，这是**错的**：`cex.json` 里这两项的 `first_diff` 都是 null（各 60 次随机记录没有差异）。道理上也说得通：|multiplier|≤2^21 时，两边的累加加舍入项在 int32 里不会溢出（最大约 2.143e9 < 2^31），所以 NEON 的精确舍入移位与 AVX2 的 32 位回绕移位一致，与 shift 的大小无关。按此推断（只是我的分析和随机测试，没有证明），必需的是：bias 等于初始化公式、|multiplier| 不使 int32 溢出。已在 pkg-v2 的 `spec.c` 注释和 ledger 的 C2 `note` 里更正。**我没有改条件和证明**（证明用了 12≤shift≤30，`ElemBridge.v`）：放宽 shift 范围会得到更强的定理，但需要改证明并重跑整核，这是监督者的决定。当前结论“在 C2 之下等价”依然成立，只是 C2 比必要的窄。
6. 旧流程里 `difftest` 依赖原目录里已经编好的 .vo，从空目录重跑会找不到 `LaneBase`；现在 G12 自己编译。旧流程也没把 `difftest/` 目录钉进 package_sha256，现在钉了（包文件数 158→98，因为去掉了预生成的 68 个 `D_*.v` 和一个游离的 `NeonScalar.glob`）。

### 重试与失败记录（本轮）
- 第一次差分测试重跑用了普通 `&` 后台，调用结束后被杀（只有 1 个 .vo），浪费约 35 分钟；之后改用 `run_in_background` 才正常。第一次重跑还暴露了上面第 6 点（找不到 `LaneBase`）。
- 工具坑：命令里有 `$VAR`、heredoc 中的花括号加引号会被拒绝，补丁都写成脚本文件执行。

---

## 结论（上一版 `work/`，runs/final1）

**完成。** 在条件 C1、C2、[VEKTO-C-018] 之下，两个**原版** XNNPACK 核（`xnn_qs8_vadd_minmax_ukernel__neon_ld64_u32` 与 `..._avx2_mul32_ld64_u16`，参数 `struct xnn_qs8_add_minmax_params`）对同一输入写出的 int8 输出逐字节相等。`proof/check.py` 从空目录运行，**rc=0（ALL GATES PASS，G1–G11）**。
原版 A≠B 的结论保留：在 `xnn_init_qs8_add_minmax_scalar_params` 的初始化像**之外**两核不等价（`difftest/cex.json` 有具体输入）。C2 是对该像的收窄，待监督者审核。

## 最终命令

```
cd work && python3 proof/check.py --jobs 32 --workdir runs/final1      # 包装脚本 scratch/run_final1.sh（timeout 36000）
```
- 运行目录：`work/`；工作目录 `work/runs/final1/`（空目录起步）。
- **退出码 rc=0**，总用时 12881 s（2026-11-10 10:48–14:23 PST）。日志 `logs/final1.log`，起止时间 `logs/final1.{start,end}`。
- 各门禁：
  - G1 identity：2 个原版与 ledger、XNNPACK 867d5a34 一致。
  - G2 lowering：规则工具对预处理单元重新生成 NEON（config-neon-xc）与 x86 两侧，与 `proof/lowered/` 逐字节相同，只有被证核带函数体。
  - G3 package：158 个包文件的 sha256 固定在 `ledger.json`，不多不少。
  - G6 contracts：两个共享合同库 sha256 与 ledger 一致；差分测试证据 68 个函数 × 60000 例，0 不一致。
  - G4/G5 lane 层：32 个 .v 加 Observation 从空目录编译，无 Admitted/Axiom/Parameter/admit；`neon_avx_run_eq`、`witness_equal` closed。
  - G11 witness：具体参数和 40 个 int8 输入满足 `equivalent` 的前置条件，实例化后定理成立，输出非常数。
  - G7 closure：被调函数全部是库 intrinsic（只有原型和合同，无函数体）、`qcp_assert`，或在各自单元内证明且合同相同的核。
  - G8 QCP：NEON 9457 s、AVX 666 s、equivalence 2 s，全部 rc=0。
  - G9 VC 证明：NEON 425、AVX 208、equiv 5 个 VC 全部 `Qed`；`Print Assumptions` 只出现白名单中的公理；耗时 3335 / 252 / 71 s。
  - G10 B1 扫描：见下。
- **NEON 整核 QCP 用了 9457 s，超过 7200 s**（我用了 14400 s 的上限）。原因：NEON 核有 32 元素、8 元素、1–7 元素尾部三段，共 457 个 VC，goal 文件 28.4 MB。之前的 u7 单独运行为 9428 s，同一量级。没有 OOM。

## B1 扫描

命令（由 `check.py` G10 对三个 goal 文件调用）：
`python3 build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py <goal>`
结果（`logs/final1.log`）：
- avx：234 VCs，2908 个 LHS 原子，**0** 个同地址重复 LHS；
- equiv：36 VCs，545 个原子，**0**；
- neon：457 VCs，93148 个原子，**0**。

写堆的被调函数都是指针形参：NEON 用 `config-neon-xc.json` 的 X-C 形式，x86 用 X-C 出参形式；没有按值结构体实参加 `where v=&x`。

## 1. 原始源码

`impl/` 为逐字节原版（`benchmark/XNNPACK` 867d5a34）：
- `qs8-vadd-minmax-neon-ld64-u32.c` sha256 `6404ecd27e3e8b90741312565b75702dae66d5823e0e0dc6b5f199a921522493`
- `qs8-vadd-minmax-avx2-mul32-ld64-u16.c` sha256 `fc2457a81052559ba63ddd03c1d0d7f9e0ca93ba363d4e38a4db236f9c3e09f2`

没有手改任何源码，没有手写的改写脚本，也没有人工审核补丁（不存在 `manual-rewrites/`）。

## 2. 差分测试与反例

- 可达集（初始化像内的参数、int8 输入）：`difftest/result-reach.json`，512000 条记录，约 3.29e11 个元素，**0 不一致**。其中 3 个 shard 在 qemu-aarch64 7.2 上偶发段错误，用另一版 qemu 重跑后干净（`difftest/rerun-{33,153,387}.json`）。
- 野参数集（随机参数）：`difftest/result-wild.json`，32000 条，7190 条不一致，**全部在初始化像之外**。
- 单项放宽的反例：`difftest/cex.json`。**更正（11-10，原报告写错了）：** 只有 |multiplier|>2^21、bias 缺舍入项、bias=0、shift=0 四条各有具体反例；shift∈1..11 与 shift=31（其余初始化条件都满足）各试 60 条随机记录**没有**差异（`first_diff: null`）。所以 C2 里 `12≤shift≤30` 比证据所需更严（见下面“pkg-v2”第 5 点）。`spec.c` 注释里的同一处错误已在 pkg-v2 中改正。
- 机理：NEON 精确计算 `(acc + 2^(s-1)) >> s`（vrshl，acc 里没有 bias）；AVX2 计算 32 位回绕的 `(bias + a·am + b·bm) >> s`，zero point 折进 bias。两者当且仅当参数在初始化像内时相等（Coq：`ElemBridge.neon_avx_elem_eq`）。

### spec.c 中的条件（标记 `[VEKTO-C-候选]`，待监督者审核）
1. **C1**：每个输入数组有 round_up(batch,8) 个可读字节（两核尾部都整 8 字节读，XNN_OOB_READS）；输出恰好写 batch 字节。
2. **C2**：参数落在 `xnn_init_qs8_add_minmax_scalar_params` 的像内：12≤shift≤30，|am|,|bm|≤2^21，bias=2^(shift-1)−am·azp−bm·bzp（`src/microparams-init.c` 896–925 行的断言）。依据只来自初始化函数。**提示：** operator API 不重新校验这些条件，release 构建可能关掉断言，所以像外的 A≠B 结论保留为主结果。
3. **[VEKTO-C-018]**（用户 P-alias 决定）：两个输入和两个输出两两不相交（分离合取）。原地计算（output==input）以及 a==b 的只读别名**不被覆盖**，这是建模限制，不是 XNNPACK 的保证。

观察关系（`spec/observation.v`）：`outputs_related x y := x = y`，即所有输出字节按 int8 逐字节相等。数据是纯整数，不涉及 NaN 与舍入模式。

环境前提（`ledger.json`）：NEON：AArch64，FPCR.RMode=RN，FZ=0；x86：MXCSR RNE，DAZ/FTZ 关闭（两个核都是纯整数，前提仅为记录）。

## 3. 规则工具与单元生成

- 工具 `tools/rvv_ptr_lower` v1.15.0；`rvv_ptr_lower.py` sha256 `93fa15c972378864846e036f61509520cf56819d6cdc75ce3d3b3cc4380edaf7`；`config-neon-xc.json` sha256 `df022550459d936238843b8c981519476e0b7921cd89a7f2abfcff6cf224fab7`（均记入 ledger，G2 核对）。
- NEON：`--isa neon --preprocessed --config config-neon-xc.json --entry xnn_qs8_vadd_minmax_ukernel__neon_ld64_u32`，输入是 shim 头加原版核的 `gcc -E` 预处理单元，输出 `OK rewrites=249`。
- x86：`--isa x86 --preprocessed --entry xnn_qs8_vadd_minmax_ukernel__avx2_mul32_ld64_u16`，输出 `OK rewrites=129`。早先 v1.12.1 因 R29（函数式宏嵌套在另一个宏的实参里）拒绝，R29m 已由监督者批准并进入新版工具，现在不再有缺口。
- 本任务没有需要的新规则，没有人工审核补丁。
- 单元注释脚本 `proof/gen/mk_{neon,avx,equiv}_unit.py` 只往工具输出里加注释（合同、循环不变量、where 子句）和一行 `#include` 合同头；脚本内断言去掉注释后的 C 记号与工具输出逐个相同；`check.py` 重新生成并比对。

## 4. 证明结构

- lane 层（`proof/bridge/*.v`，`contracts/`）：
  - `contracts/avx/AvxLists.v`（33 个具名函数）、`contracts/neon/NeonLists.v`（35 个）：每条 intrinsic 一个具名 Coq 函数；
  - `ElemBridge.v`：像内逐元素相等 `neon_avx_elem_eq`；
  - `AvxBlocks*.v`、`AvxTail.v`、`AvxKernel.v`、`AvxRun.v`，`NeonBlocks.v`、`NeonTail.v`、`NeonKernel.v`、`NeonRun.v`：块、尾部、主循环的 lane 模型；
  - `Equivalence.v`：`neon_avx_run_eq`；`Witness.v`：非空性见证。
- QCP 层：三个单元，合同和循环不变量把 C 核与 `nl_vadd` / `avx_run` 等 lane 模型关联：
  - NEON：Ensure 为 `CharArray::full(output, batch, nl_vadd(参数, sublist(0,batch,A), sublist(0,batch,B)))`，三段循环各有 Inv 和 Assert；
  - AVX：同形；
  - equivalence：`spec.c` 的 `equivalent` 依次调用两核，Ensure 为 `outputs_related`。
- VC 证明：`proof/gen/gen_proofs.py` 生成每个 VC 的引理和 `Final.v`（实例化 `VC_Correct`，`Print Assumptions`）；手写 tactic 在 `proof/gen/manual_{neon,avx,equiv}.py` 与 `proof/qcp/*.v`（`NeonUd.v` 由 `gen_ud.py` 生成，`check.py` 重新生成并比对）。没有 `Admitted`、`Axiom`、`Parameter`；`Print Assumptions` 只允许 `proof/assumptions-allowlist.STANDARD.txt` 中的库公理（Coq 标准库的 5 个经典/外延公理，QCP 的 C 模型 Parameter/Axiom，用户已在 11-07 批准）。
- 合同库与差分测试：每个 ISA 一个共享库（sha256 在 ledger），合同为函数式（lane = 具名 Coq 函数作用于输入 lane）。68 个具名函数各 60000 例对真实指令（AVX 本机，NEON qemu-aarch64）做差分，0 不一致（`logs/lanes-60000.log`，灵敏度检查 `logs/mutcheck.log`）。这是忠实性证据，不是证明。

## 5. 修改清单

- 规则工具输出：`proof/lowered/{neon,x86}/`（G2 每次重新生成并比对）。
- 新增条件：C1、C2、[VEKTO-C-018]，依据见第 2 节。
- shim：`contracts/include`（NEON）和 `contracts/include-x86`（x86）的声明式头，由 `gen_shim_*.py` 生成；intrinsic 只有原型和合同，没有函数体。
- 没有使用 `kdup_*` 之类的引理。

## 6. 发现的问题

QCP：
1. **循环 Inv 的纯 `||` 分支会丢局部变量 cell：** 如果某个分支没有提到该变量，QCP 就丢掉它的 cell，之后的 VC 缺资源。规避：在该分支里加 `input_a == input_a` 这样的无害提及。
2. **do-while 末尾 Inv 对奇数 batch：** 最后一次 1 字节尾部存储不推进 `output`，退出分支必须写 `output + k % 2 == output@pre + k`。我最初的 Inv 对奇数 batch 为假，`entail_wit` 不可证。这是我标注的错误，不是规格弱化（Require/Ensure 没改）。
3. 同一个单元目录上两次 QCP 并发运行会互相覆盖，产生 "cannot read back staged output" 的 rc=1；`runqcp_prog.sh` 已加 flock 守卫。

Coq：
4. `AvxBlocks16.v` 曾因 `repeat apply Forall_app; … first [apply Forall_firstn | …]` 引用了 Coq 8.20 标准库里不存在的 `Forall_firstn`/`Forall_skipn`，`repeat` 吞掉找不到变量的错误后无限循环并 OOM（约 11 分钟，8 GiB 与 32 GiB 下都 OOM）。修复：显式写引理，先证 8 元素抽象引理再实例化。
5. NEON 的 37 个 `entail_wit`/`return_wit` 要靠手写 tactic：`rchain0`（合并输出 CharArray 分块）、`rnlfix`（把合并后的输出改写成 `nl_vadd`）、`rzero1`（零长度 undef_full）、`rmods`（奇数 batch 的 div/mod 事实给 lia）、`rinfeas`（矛盾的 `Z.land` 假设）；`entail_wit_4` 按 batch=1..7 分七种情况。

未发现新的 XNNPACK 缺陷；A≠B 在初始化像之外这一点是 L1 的条件结论，已保留。

## 7. 重试与失败记录

- NEON 单元 Inv 经过 u3→u4→u5→u6→u7：
  - u3（13775 s）的 Assert/Inv 写错（尾部 Assert 指针没加 8；do-while 末尾 Inv 要求 k%8==0，而 else 退出时 k=batch@pre），结果作废；
  - u4 9562/11917 s；u5 9095–9520 s（有一次因重叠启动 rc=1）；u6 6404 s，rc=1（staged output 读回失败，out/ 为空）；u7 9428 s，rc=0，随后的 VC 证明基于 u7。
- 一次 QCP 启动在上下文重置时被打断，没有 `rc.txt`，已重新启动。
- 多次被 `timeout` 杀掉的探测编译；`EquivPost` 一度挂起（已改 tactic）；AVX final 一次 tactic 失败（`++` 作用域，已修）；NEON 起初有 26 个 VC 报 "No applicable tactic"（见第 6 节第 5 点）。
- 工具坑：命令行会把 `!=` 转义成 `\!=`，`check.py` 一度 SyntaxError，用 sed 修正；用 `pkill -f` 时误杀了自己的 shell 和正在运行的 sweep，之后改成按文件活动判断，并重新计算剩余 VC。
- 最终的 `runs/final1` 是一次从空目录开始的完整运行，没有重试；它不依赖任何旧日志或旧 `Qed`。
- 结束时已确认没有残留的 coqc/qcp 进程。

## 8. 待监督者审核 / 下一步

- 审核 C1、C2、[VEKTO-C-018]。C2 的依据只是初始化函数的断言；不接受该收窄时，结论应写成"仅在初始化像内等价，像外不等价"。
- 原地计算（output==input）未覆盖；若需要，要换成别名友好的合同，并要新的 P-alias 决定。
- 若要缩短 NEON 的 QCP 时间（9457 s），可把 32 元素主循环与 8/尾部拆成两个单元；这会改变 `check.py` 的结构，我没有做。
