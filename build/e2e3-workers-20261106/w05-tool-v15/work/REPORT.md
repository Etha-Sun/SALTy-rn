# W05 报告（第 16 轮 = v1.18 在最前；第 15 轮 v1.17 及更早各轮保留在后）

# 第 16 轮：rvv_ptr_lower v1.18（R51 去掉 `__builtin_expect` 分支提示）

## 结论

**完成（待监督者复检）。** v1.18 在我的 v1.17 上实现了 R51，验收全部达成：(1) E1 c03 的探针形态（`return __builtin_expect(nc >= 16, 1) != 0;`，带规格）：v1.17 输出 QCP rc=1（`Use of undeclared identifier __builtin_expect`），v1.18 输出 `return (nc >= 16) != 0;` QCP rc=0，符号执行成功；真实的 f32-gemm Bopt 与 Bopt_fixed（`--isa rvv`）：输入里 33 处 `__builtin_expect`（32 处调用 + 注释里 1 处），v1.17 输出里 33 处，v1.18 输出里只剩注释里的 1 处；(2) 规则夹具全集 462/462（v1.17 的 447 + R51 的 15）；(3) 变异 12/12 咬住（0 NO-BITE，0 INCOMPLETE）；(4) 回归相对 v1.17 只有含这个 builtin 的文件变化（见下）。**注意：含 `__builtin_expect` 的是 RVV Bopt 源（f32-gemm），NEON 的 A 源（f32-gemm/igemm）没有这个 builtin。**

## 最终命令与结果

工作目录 `work/`；交付 `rvv_ptr_lower-v118/`（版本串 `rvv_ptr_lower 1.18.0`），基线 `rvv_ptr_lower-v117/`（未动）。

| 项 | 命令 | 结果 | 日志 |
|---|---|---|---|
| 真实 GEMM 文件 | `bash scratch/real118.sh`（`pkg/variants/f32-gemm-minmax.Bopt_fixed.c`、`regress/rvv-src/f32-gemm-minmax.c`（与 E1 的 `impl/f32-gemm-minmax.Bopt-rvv.c` 同哈希 `e1287e7d…2ba0`）、igemm Bopt_fixed，`--isa rvv`，v1.17 与 v1.18 并排） | gemm-fixed：v1.17 `rewrites=439`，v1.18 `rewrites=447`（多 8 个，见下），0 拒绝；gemm-bopt：379 → 387；v1.18 输出里 `__builtin_expect` 只剩注释；确定（两次 `diff -r` 相同）；igemm Bopt_fixed 没有这个 builtin，输出不变 | `logs/real118.out`、`v118/real/` |
| QCP（探针形态） | 同一脚本：`v118/qcp/probe.c`（E1 `phase2k-expect01/probe.c` 的形态，但不加原型）经 `--isa neon --preprocessed`，再 `qcp` | v1.17 输出：`qcp rc=1`，`Use of undeclared identifier __builtin_expect`；v1.18 输出：`return (nc >= 16) != 0;`，`qcp rc=0`，`Successfully finished symbolic execution`（5 个 VC，B1 扫描 0 个重复地址，`logs/b1-scan-v118.log`） | `v118/qcp/q-v11[78]/qcp.log` |
| 规则夹具全集 | `bash regress/rtfull118.sh`（35 个前缀块并行） | **462/462 如预期**，35 块 rc=0，无 FAIL | `logs/rtfull118-*.log`、`logs/rtfull118-summary.log` |
| 变异（12 个） | `bash regress/mutants118.sh` | **12 BITES / 0 NO-BITE / 0 INCOMPLETE** | `logs/mutants118-final.log` |
| RVV 35 + NEON 40 回归 | `bash regress/reg118.sh`；`compare118.py regress/out-v117 regress/out-v118 --depth=2 --expect-changed=rvv/f32-gemm-minmax` | 75 个目录，74 个逐字节相同，1 个 R51-ONLY（rvv/f32-gemm-minmax），0 错误 | `logs/regress-v118.log`、`logs/out-v118-vs-117.cmp` |
| x86 六组 | `x86/run_x86_118.sh` | 29 个目录全部相同 | `logs/x86-cmp118.log` |
| HVX 五组 | `bash hvx/regen118.sh` | 四组相同；`o17pp`（`s8-rmax.pp.c`，预处理单元）变了一行：`if (__builtin_expect(!!(batch != 0), 0))` → `if ((!!(batch != 0)))`（XNN_UNLIKELY 展开出来的调用，R51-only） | `logs/hvx-regen118.log` |
| 其他单元 | `bash scratch/unlocked118.sh`（v1.17 与 v1.18 并排） | 14 个逐字节相同；三个含 libc/内建头里 `__builtin_expect` 的预处理单元（W19 预处理、W15 vcopysign AVX、vabs）是 R51-ONLY | `logs/unlocked118.log` |

**回归比较的口径（`compare118.py`）：** R51-ONLY = `.c` 里变化的行（旧行含 `__builtin_expect`）把 `__builtin_expect(e, c)` 换成 `(e)`、去掉空白和 `!= 0` 后等于新行；json 去掉 R51 事件和原文含 `__builtin_expect` 的其他事件后相等。**一个需要解释的连带变化：** v1.17 的规范化规则 R36（`while (X)` → `while (X) != 0`，v1.12.1）对 32 个 builtin 调用里的 24 个（`while` 条件）加了 `!= 0`；R51 先运行、把调用去掉后，条件已经是比较，R36 不再触发，所以 v1.18 输出是 `while ((nc >= 16)) {`（而不是 `while ((nc >= 16) != 0) {`），RVV 目录里不再生成 `f32-gemm-minmax.normalized.c`（它只记录这些 `!= 0`），`rewrites` 计数 +8（32 个 R51 事件 − 24 个 R36 事件）。我核对过 `lowering.json`：去掉 R51 事件和那 24 个 R36 事件后，其余 355 个事件两版完全相同。两种写法等价（条件里的 `X != 0` 与 `X` 对整数/比较结果相同）。

## 修改清单

- **R51（`rvv_ptr_lower-v118/rvv_ptr_lower.py`，所有 ISA，在 R49 之后、R23 之前）：** `__builtin_expect(e, c)` 与 `__builtin_expect_with_probability(e, c, p)` → `(e)`，`e` 的文本逐字复制（括号配对切分参数，所以 `e` 仍恰好求值一次）。条件：被调的 `FunctionDecl` 是 clang 的隐式内建声明（`isImplicit`；程序里自己声明了同名函数的一律拒绝，clang 不允许定义同名函数）；`c`（和 `p`）是常量表达式（字面量、枚举常量、`sizeof`、算术/比较/逻辑运算、转换）；参数个数正确；调用写在主文件的文本里（宏展开出来的不处理，也不拒绝）；调用是条件位置（if/while/do/for 的条件、`?:` 的条件、`!`/`&&`/`||` 的操作数、与整数字面量做 `==`/`!=`），且 `e` 的类型是整数、bool 或指针。其他一律拒绝（R51，写明原因）。开关 `enable_r51`（缺省开，不改任何 config 文件）。
- **语义依据（已写进 README）：** GCC 手册：返回值就是 `exp`，`c` 只是提示。**我加了一个监督者没有写的限制：** 调用把 `e` 转成 `long` 再返回 `long`，`(e)` 的类型是 `e` 的类型；在算术里（`long` 与 `int` 的运算宽度不同）和浮点 `e`（转 `long` 会截断）里两者不等，所以只在条件位置、且 `e` 是整数/bool/指针时改写，其余拒绝（见决策项 1）。GEMM 里的所有使用都是条件位置。
- **夹具：** 新文件 `rule_tests_v118.py`（15 个：正例在 neon/x86/rvv 配置下各一个——14 处调用覆盖 if/while/do/for、`?:`、`!`、`&&`、`== 1`、`!= 0`、`0 == …`，整数/bool/signed char/unsigned long long/指针的 `e`，枚举常量、`1 + 0`、`sizeof` 表达式作提示，`e` 有副作用（`bump()`）仍只求值一次，宏展开的调用不动，原程序与改写后的程序在宿主 gcc `-O0/-O2` 下输出相同；开关关闭的对照；拒绝 10 个（00–09）：用户声明的同名函数、提示不是常量、用在算术里、作实参、作返回值、浮点 `e`、调用嵌套、与非字面量比较、with_probability 的提示不是常量、与字面量比较但经过加法；"不处理"1：其他内建、名字相近的函数、宏里的调用）。`rule_tests.py` 加一行载入它。
- **变异：** `regress/mutants118.py`（12 个）：从不触发、开关被忽略、用户声明被当成内建、非常量提示被放行、条件以外的位置被放行、浮点 `e` 被放行、与非字面量比较被当成条件、with_probability 按两个参数读、do-while 与 for 的条件取错子节点、替换丢括号、替换保留了提示而不是 `e`。
- **脚本：** `regress/compare118.py`、`regress/reg118.sh`、`regress/rtfull118.sh`、`regress/mutants118.sh`、`x86/run_x86_118.sh`、`hvx/regen118.sh`、`scratch/real118.sh`、`scratch/unlocked118.sh`、`scratch/rt118.sh`、`scratch/readme118.py`、`scratch/mkcompare118.py`、`scratch/patchcmp118.py`。

配置与文件 sha256（`logs/sha256-v118.txt`）：

- `rvv_ptr_lower-v118/rvv_ptr_lower.py` `f9c2265ccadf7ca52bc47f248fe37e94c6d8c41db9ebf6ee3ff70511bae68cc2`（`rvv_ptr_lower 1.18.0`）
- `config.json` `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`；`config-neon-xc.json` `df022550459d936238843b8c981519476e0b7921cd89a7f2abfcff6cf224fab7`（与 v1.17 相同）
- `README.zh-CN.md` `a799c26cac8a0ba649c3c4ce9b337dc5104452ba0cd008dd57eb18cd19dd3c5c`；`rule_tests.py` `93e20399ae64aba23710426524c600dec57dfab2d9023672a80baf4a054cbe1b`；`rule_tests_v118.py` `d40adfbe05e3821261512d0b896b5b738244cfc6f58dde0fb42f344beea708d8`
- `regress/mutants118.py` `7c91e64ede08d1224e6b71dbd180576f4ba4722bfbd2eca0d44c413153c4bb18`；`regress/compare118.py` `5c41f6f9463196ed3e693be03398baab04f643d2071b142120ab5c9f4ebd0bf2`（其余见 `logs/sha256-v118.txt`）
- 输入：`regress/rvv-src/f32-gemm-minmax.c` `e1287e7debab605b7b07e1cafb79e5f7e07f31e808b216280c5c42b63ae2afa0`，E1 的 `pkg/variants/f32-gemm-minmax.Bopt_fixed.c` `8ee958a106e039fd7b29d967c5d7f002152ce9b7c035511ff3d8e7d7e338a6ad`

## 发现的问题与限制

- **QCP 缺陷（本轮确认）：** QCP 2.1.4 不认识 `__builtin_expect`：无声明时 `Use of undeclared identifier`，声明原型后 `Cannot find the function spec name anonymous`（E1 的记录）。
- **QCP 证据的范围：** 只验证了探针形态的符号执行；真实 RVV GEMM 单元需要 RVV 的 shim 和合同（E1 的 pkg），我没有在本轮单独跑 QCP 解析它（时间和额度），改为核对输出文本：v1.17 → v1.18 的差异只是这些调用（`diff` 64 行，两版的 `lowered.c` 逐行对应）。
- **没有处理的情形：** (a) 未预处理源码里经头文件宏展开的调用（`XNN_LIKELY(x)`）：不在主文件文本里，不改；这些单元要用预处理输入（预处理后宏已展开，R51 会处理）；(b) 条件以外的使用（算术、实参、返回值）：拒绝，不泛化成 `(long)(e)`，需要时再提规则。
- **没有变异覆盖的检查：** (a) 调用嵌套在第一个参数里（`__builtin_expect(__builtin_expect(x, 1), 1)`）：内层调用的值在外层的实参位置，被"条件位置"检查拒绝；我曾写了专门的嵌套检查，发现它与该检查冗余（去掉后夹具照样拒绝），所以删掉了代码，夹具保留；(b) 括号定位和 `(` 的纯文本检查、参数个数检查（clang 先拒绝错误个数）。
- **R36 的连带变化：** 见上（R51 在规范化之前运行，24 个 `while` 条件不再需要 `!= 0`）。

## 决策项（需要监督者裁定）

1. **只在条件位置、且 `e` 是整数/bool/指针时改写**（监督者写的是"把 `__builtin_expect(e, c)` 改成 `(e)`"）。理由：调用的类型是 `long`，`(e)` 的类型是 `e` 的类型，在算术和浮点 `e` 的情形里不等价。如果希望覆盖算术用法，应改写成 `(long)(e)`（与调用完全等价，但多一个 cast，QCP 能接受 cast），请裁定。
2. **宏展开的调用不处理、不拒绝**（保证 NEON 未预处理的 A 源回归不变，它们的 `XNN_LIKELY` 带 `__builtin_expect`）。
3. **R36 的 `!= 0` 因此消失**（见上），两种写法等价。
4. **预处理单元里的 libc/内建头文本里的 `__builtin_expect` 也被改写**（W19/W15/vabs 的预处理输出、HVX 的 `s8-rmax.pp`），只在条件位置、满足同样的条件，不影响行为。

## 重试与返工

- 第一版夹具：clang 不允许程序定义同名函数（解析错误），改为"用户声明了兼容原型"（AST 里被调的是用户声明，不是隐式声明）；with_probability 的概率不是常量时 clang 直接报错，删掉这个夹具；事件数我数错了（15 → 14）。
- 第一次变异运行：10 BITES + 3 NO-BITE：夹具编号写错了（拒绝夹具删掉一个后重新编号）；"嵌套"变异被条件位置检查遮蔽（见上，删掉冗余代码和变异）。
- `compare118.py` 第一版把 R36 的连带变化算成"其他差异"（见上），改为去掉原文含 `__builtin_expect` 的事件后比较，并允许只记录这些 `!= 0` 的 `normalized.c` 不再生成；回归本身没有重跑（比较的输入没变）。
- 过程性：沙箱拒绝带 `&&`/`;` 的复合命令和 `$VAR`，改成脚本文件与单条命令。

## 清理

无残留 qcp/coqc/规则测试进程；本轮的 `r51exec_*` 等调试目录已清理。

---

# 第 15 轮：rvv_ptr_lower v1.17（R49 删除显式 cast 类型名里的 restrict）

## 结论

**完成（待监督者复检）。** v1.17 在我的 v1.16 上实现了 R49，验收全部达成：(1) E1 c03 的最小复现 `restrict.c` 和真实的 f32-igemm X-C 单元（`unit.i`）经 v1.17 生成后 QCP 2.1.4 都 rc=0（v1.16 的输出都是 rc=1，`unexpected token 'restrict'; expected ')'`）；(2) 规则夹具全集 447/447（v1.16 的 441 + R49 的 6）；(3) 变异 12/12 咬住（0 NO-BITE，0 INCOMPLETE）；(4) 回归相对 v1.16 只有两个含 restrict cast 的 NEON 文件变了（f32-igemm-minmax、qd8-f32-qc8w-igemm-minmax），变化只是 cast 类型名里的 `restrict` 记号（`compare117.py` 逐行核对），其余 RVV/NEON 73 个、x86 29 组、HVX 五组、前几轮解锁的 14 个运行逐字节相同。另有 f32-igemm A 的 QEMU 差分（原版 vs 改写版，三个优化级别全部相同，篡改对照全部不同）。

## 最终命令与结果

工作目录 `work/`；交付 `rvv_ptr_lower-v117/`（版本串 `rvv_ptr_lower 1.17.0`），基线 `rvv_ptr_lower-v116/`（未动；仓库里的工具目前是 v1.15）。

| 项 | 命令 | 结果 | 日志 |
|---|---|---|---|
| 默认配置生成 | `bash scratch/final117.sh`（内含 `scratch/run1.sh rvv_ptr_lower-v117 regress/neon-src/f32-igemm-minmax.c v117/igemm --isa neon`，qd8 版同理） | f32-igemm `OK rewrites=1`（只有 R49 一处，v1.16 是 0 处），qd8-f32-qc8w-igemm `OK rewrites=91`；rc=0；确定（两次 `diff -r` 相同）；幂等（对输出加 `--lowered-input`，rewrites=0）；f32-igemm 输出与 v1.16 输出只差第 94 行：`(const float**restrict)` → `(const float**)` | `logs/final117.out`、`v117/igemm*`、`v117/qd8igemm*` |
| 验收：E1 c03 最小复现 | `bash scratch/real117.sh`：`restrict.c`（sha256 `b7711da5…871e`）经 `--isa neon --preprocessed` 生成，再 `qcp` | v1.16 输出：`qcp rc=1`，`Syntax error: unexpected token 'restrict'; expected ')' in unit.c:6:19`；v1.17 输出：`qcp rc=0`，`Successfully finished symbolic execution`，参数 `const float **restrict a` 保持不变 | `v117/real/min-v11[67]-qcp/qcp.log` |
| 验收：E1 c03 真实 X-C 单元 | 同一脚本：`unit.i`（sha256 `4214eccf…f0c2`，E1 的 `phase2d-neon-lower02/f32-igemm-minmax/unit.i`）用 `--isa neon --preprocessed --config config-neon-xc.json` 生成，再把 `qcp_neon_ptr_ops.proto.h` 的原型放到函数之前，`qcp` | v1.16：`OK rewrites=50`，QCP rc=1（`unit.c:183:24`，同一个 cast）；v1.17：`OK rewrites=51`，QCP rc=0。两份输出只差一行 `a = (const float**restrict) ((uintptr_t) a - ks);` → `a = (const float**) ((uintptr_t) a - ks);`。**注意：`test_neon` 没有规格，QCP 只解析了函数体，没有生成 VC** | `v117/real/igemm-v11[67]*/` |
| QEMU 差分 | `bash scratch/qemu117.sh`（zig clang 20.1.2 编 aarch64，真 `arm_neon.h`，`v117/qemu/drv_igemm.c`；原版 A vs v1.17 默认配置输出；`-O0/-O1/-O2`）；`bash scratch/qemu117.sh tamper` | 每个优化级别 1200 个参数组合（间接表项数 1..5、kc 8..48 字节、nc 1..20（含多块回绕，即这个 cast 执行的情形）、a_offset 0/16，随机数据，表里有 zero 指针，多余表项指向有效但不同的缓冲区）：stdout **逐行相同**；篡改对照（不回绕 `a`，即 `- 0`）704 行不同 | `logs/qemu117.log`、`logs/qemu117-tamper.log` |
| 规则夹具全集 | `bash regress/rtfull117.sh`（34 个前缀块并行，每块独立 `--out`，开头 `rm -rf`） | **447/447 如预期**，34 块 rc=0，无 FAIL | `logs/rtfull117-*.log`、`logs/rtfull117-summary.log` |
| 变异（12 个） | `bash regress/mutants117.sh`（运行前断言每个 `old` 串恰好出现一次，每个变异指定非空的"必须失败"夹具列表） | **12 BITES / 0 NO-BITE / 0 INCOMPLETE**，`exit=0` | `logs/mutants117-final.log`、`regress/mutants117/mutants.json` |
| RVV 35 + NEON 40 回归 | `bash regress/reg117.sh`（内含 `regress/go.sh`，开头先 `rm -rf` 旧输出）；`python3 regress/compare117.py regress/out-v116 regress/out-v117 --depth=2 --expect-changed=neon/f32-igemm-minmax,neon/qd8-f32-qc8w-igemm-minmax` | go.sh `exit=0`；**75 个目录，73 个逐字节相同，2 个 R49-ONLY（预期），0 错误**。R49-ONLY 的含义：`.normalized.c` 里变化的行，把 v1.16 的行去掉 `restrict` 和空白后等于 v1.17 的行（行数相同）；json 只多 R49 事件、输出哈希不同；`stdout.txt` 只有 `rewrites=N` 不同 | `logs/regress-v117.log`、`logs/out-v117-vs-116.cmp` |
| x86 六组 | `x86/run_x86_117.sh`；`compare117.py x86/o116 x86/o117` | 29 个目录全部相同 | `logs/x86-run117.log`、`logs/x86-cmp117.log` |
| HVX 五组 | `bash hvx/regen117.sh` | 五组全部相同 | `logs/hvx-regen117.log` |
| 其他单元 | `bash scratch/unlocked117.sh`（v1.16 与 v1.17 并排，每对 `compare117.py --depth=0`） | W19 两个、W13、W26 SSE、W26 NEON、W15 HVX 与 AVX、vabs、W25、W09、maxpool/argmaxpool 四个运行共 14 个逐字节相同；f32-igemm、qd8-f32-qc8w-igemm、E1 c03 的 X-C 单元三个运行是 R49-ONLY | `logs/unlocked117.log`、`unlocked117/` |

**B1 扫描：** 本轮 QCP 产出的 goal：最小复现（1 个 VC）和真实 X-C 单元（0 个 VC，函数无规格）：`python3 ../../w18-qcp-byvalue-audit/work/tools/scan_goal.py v117/real/min-v117-qcp/gen v117/real/igemm-v117-qcp/gen` → 1 VC，0 个 LHS 点到原子，0 个重复地址 VC（`logs/b1-scan-v117.log`）。NEON 一侧用 `config-neon-xc.json`（sha256 `df022550…cab7`，本轮未改）。

**宿主差分的范围：** X-C 的 NEON 单元不能对真实 `arm_neon.h` 编译（第 12 轮已记），所以 QEMU 差分用默认配置的输出；X-C 配置下 R49 的事件与默认配置相同（同一阶段、同一代码），由 QCP 解析确认。

## 修改清单

- **R49（`rvv_ptr_lower-v117/rvv_ptr_lower.py`，所有 ISA，在 R48 之后、R23 之前）：** 找到每个显式 cast（`CStyleCastExpr`）的 `(`（宏体或宏实参里的 cast 取它在主文件里的书写位置，每个位置只改一次，所以宏的所有展开同样生效），按括号配对找到类型名结尾，扫描其中的记号（跳过注释），删掉 `restrict`（及 GNU 拼写 `__restrict`、`__restrict__`）记号和它后面的空白；如果它是类型名里最后一个记号，前面的空白也去掉。每个 cast 记一条事件（改写前后的括号文本）。类型名之外的文本不动；形参、局部和文件作用域声明、typedef、结构成员、`sizeof` 里的类型名、复合字面量、字符串、注释都不动。改写后重新解析，所有显式 cast 的类型（去掉 restrict 和空白）必须与改写前相同，否则以 INTERNAL 拒绝（clang 的 AST 里 cast 类型本身不带 restrict，所以这个检查只能保证 const/volatile/指针层数没被碰）。开关 `enable_r49`（缺省开，不改任何 config 文件）。
- **语义依据（已写进 README）：** C11 6.5.4p5（cast 的结果不是左值）、6.3.2.1p2（右值失去限定，所以 cast 表达式的类型是无限定版本）、6.7.3p8（restrict 只涉及通过受限指针类型的左值访问的对象）；函数指针类型里形参的限定符按 6.7.6.3p15 在类型兼容性里被忽略。
- **GNU 拼写：** 我探测了 QCP：`__restrict`、`__restrict__` 在 cast 里同样报 `Syntax error: unexpected token identifier; expected ')'`（`scratch/spell117.sh`）。R19（v1.4，规范化阶段）已经把这两种拼写改成 `restrict`，而 R49 在 R19 之前运行，如果 R49 只认 `restrict`，R19 会把 cast 里的 GNU 拼写变成 `restrict` 再留下。所以 R49 认三种拼写。**这超出了监督者写的"restrict"，见决策项 1。**
- **夹具：** 新文件 `rule_tests_v117.py`（6 个：正例在 neon/x86/rvv 配置下各一个——紧凑与带空格的写法、两层 restrict、与 const/volatile 并存、指向数组的指针类型 `(int (*restrict)[4])`、嵌套 cast、函数指针类型的 restrict 形参 `(void (*)(int *restrict))`、for 头里的 cast、文件作用域初始化式里的 cast、宏体里的 cast（只改一次，三处展开）、注释里的 `restrict` 保留、两种 GNU 拼写；每个都核对精确的改写文本、剩下的 `restrict` 只在声明里（形参和 for 头里的局部 `restrict p`），并让原程序与改写后的程序在宿主 gcc `-O0/-O2` 下输出相同；"不处理"1——typedef、结构成员、形参（含 `a[restrict]`）、局部、文件作用域、`sizeof`、复合字面量、typedef 带进 cast 的 restrict、字符串、注释、标识符 `restricted` 都保持，无 R49 事件；开关关闭的对照 1；没有 restrict 的 cast 不动 1）。`rule_tests.py` 加一行载入它。
- **变异：** `regress/mutants117.py`（12 个）：从不触发、开关被忽略、只删第一个 restrict、复合字面量也被改（不是 cast）、宏体里的 cast 找不到、同一书写位置每个展开改一次（重复编辑）、类型名在第一个 `)` 结束、删后空白保留、末尾空白保留、扫描注释里的词、GNU 拼写不认、const 一起被删。
- **脚本：** `regress/compare117.py`（按目录比较；允许的变化只有"行去掉 restrict 和空白后相同"的 `.c` 行、只多 R49 事件的 json、`stdout.txt` 里的 `rewrites=N`）、`regress/reg117.sh`、`regress/rtfull117.sh`、`regress/mutants117.sh`、`x86/run_x86_117.sh`、`hvx/regen117.sh`、`scratch/unlocked117.sh`、`scratch/final117.sh`、`scratch/real117.sh`、`scratch/qemu117.sh`、`scratch/rt117.sh`、`scratch/spell117.sh`、`scratch/readme117.py`，测试材料 `v117/qemu/drv_igemm.c`。

配置与文件 sha256（`logs/sha256-v117.txt`）：

- `rvv_ptr_lower-v117/rvv_ptr_lower.py` `f39141a03c6cbc6aa91c93749efaffaaa680067fa6db5068cf44636587ee7c54`（`rvv_ptr_lower 1.17.0`）
- `config.json` `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`；`config-neon-xc.json` `df022550459d936238843b8c981519476e0b7921cd89a7f2abfcff6cf224fab7`（与 v1.16 相同）
- `README.zh-CN.md` `b1e30afa6bbf5fd72c7f9396b864672233d1b4c959bc3865509272298b516b02`
- `rule_tests.py` `7b38a7b85c150a0cd8914f46c2158d44da3e759d28ab6a8dab81ef3de57e7164`；`rule_tests_v117.py` `0250866aec29c34650e252a37a3f4842d87eba172fe791bd8965bedab9b17a21`
- `regress/mutants117.py` `046a330db691e0972419e3ca9f324809ec1c84d0bc79bc77fa70243fb7cd932c`；`regress/compare117.py` `f41e78dc0e4872467f448497817d3990ce873519eb67c220eef85eef4e9760ca`；其余见 `logs/sha256-v117.txt`
- 输入：`regress/neon-src/f32-igemm-minmax.c` `e7a1cb0fa88abfc4588d289781c03daf29832466fbdcc88861fc3f6cf2683b6a`（与 E1 的 `c03-gemm-igemm/work/impl/f32-igemm-minmax.A-neon.c` 同哈希），`regress/neon-src/qd8-f32-qc8w-igemm-minmax.c` `4547988ffad20dcf9a94335805d7901d6732aa659c2fbe2dc490d8c90a44bfc8`；E1 的 `restrict.c` `b7711da58632b21462fba7867d56e5d708dd53794b926223952f8b4b3d7e871e`，`unit.i` `4214eccff116320afcb5599b074f9427cbdb244b4bee51e7576415aafd9df0c2`
- 输出：`v117/igemm/f32-igemm-minmax.normalized.c` `b85256de23c613fde96f42295ff39356b5282870302bb2b153bfa19b765da73b`；X-C 单元输出 `v117/real/igemm-v117/unit.normalized.c` `cb8f7100c2c6cf770a8efa0a308368606d7fb3981a1857f0b375046fc02c7f2a`

## 发现的问题与限制

- **QCP 缺陷（本轮确认）：** QCP 2.1.4 不接受 cast 类型名里的 `restrict`、`__restrict`、`__restrict__`（`unexpected token ... expected ')'`），但接受声明里（形参、局部）的 `restrict`。这就是 R49 的依据。
- **QCP 证据的范围：** 真实 f32-igemm X-C 单元只确认了解析（`test_neon` 没有规格，没有生成 VC）；把整个单元带规格地符号执行需要 NEON 合同库和归纳不变式，属于 E1 的证明工作。E1 的 REQUEST-TOOL 提到的 do/for/if 崩溃（QCP-006，rc=-11）与本规则无关，本轮没有处理。
- **没有处理的情形：** (a) 经 typedef 带进 cast 类型名的 restrict（`typedef int *restrict rp; (rp) x`）和展开成限定符的宏（`#define Q restrict` 然后 `(int *Q)`）：restrict 不在 cast 的文本里，不改（夹具固定了 typedef 的情形）；这时 typedef 声明本身含 restrict，QCP 能否接受这种 typedef 我没有验证；(b) 主文件之外（头文件）里的宏体里的 cast：不能改头文件，不处理；预处理单元里宏已展开，不受影响；(c) 复合字面量 `(int *restrict){…}` 的类型名不是 cast，不改，QCP 可能同样不接受，需要时再提规则。
- **没有变异覆盖的检查：** (a) 自检（改写后所有 cast 的类型与改写前相同）：被夹具的精确文本断言遮蔽，没有单独的变异；(b) `T[loc["offset"]] == "("` 的防御检查（cast 的起点不是 `(`，只会出现在异常的宏写法里）；(c) "类型名的括号没有闭合"的 Reject。
- **第一版自检误报：** clang 对函数指针类型的 cast 会在类型字符串里保留形参的 `restrict`（`void (*)(int *restrict)`），而对其他 cast 的类型不保留，所以按字符串比较改写前后的类型会误报 INTERNAL。改为比较时去掉 restrict 和空白。

## 决策项（需要监督者裁定）

1. **R49 也认 GNU 拼写 `__restrict`、`__restrict__`（超出"restrict"的范围）：** 理由见上（QCP 同样拒绝；R19 本来就把它们改成 `restrict`，不认的话 R19 会把 cast 里的拼写变成 `restrict` 留下）。如果不接受，把 `R49_SPELLINGS` 改回 `("restrict",)`，对应夹具和变异要跟着调整。
2. **宏体或宏实参里的 cast（主文件内）按书写位置改一次：** 同一个宏的所有展开同时改变。这对 QCP 是需要的（展开后的 cast 才是 QCP 看到的），语义依据同上。
3. **函数指针类型的形参里的 restrict 也删：** 属于 cast 的类型名，QCP 同样拒绝；6.7.6.3p15 保证不改变类型兼容性。
4. **自检只比较"去掉 restrict 和空白"的类型**，不能证明 `restrict` 以外的记号没动；这由精确文本夹具和变异保证。
5. **复合字面量和 typedef/宏带进来的 restrict 暂不处理**，需要时再提规则。

## 重试与返工

- 第一版 R49 只处理主文件里的"平凡位置"的 cast，不处理宏体里的 cast；加了书写位置（`spellingLoc`）与去重后才覆盖宏体和宏实参。
- 自检第一版按字符串比较类型，对函数指针类型的 cast 误报 INTERNAL（见上），修后重跑。
- 夹具第一版的期望数目写错（残留 `restrict` 的个数、事件个数；注释里的 `restrict` 被 `code_only` 去掉，所以要在含注释的文本里断言）；GNU 拼写加入后，`R19` 把声明里的 GNU 拼写改成 `restrict`，期望文本相应改写；事件数 17（我曾误改成 16，再改回）。
- 第一次变异运行是在加入 GNU 拼写之前（11 个，全部咬住）；加入后"const 一起被删"变异的 `old` 串失效，运行前的唯一性断言抓到（0 个变异被运行），改串后重跑；最终运行 12/12。
- `compare117.py` 第一版把 `stdout.txt` 里 `rewrites=N` 的变化算成"其他差异"（两个 igemm 目录报错），改为只允许该数字不同后重新比较（回归本身没有重跑，比较的输入没变）。
- 过程性：沙箱拒绝带 `&&`/`;` 的复合命令和 `$VAR`，改成脚本文件与单条命令；`scratch/unlocked117.sh` 第 2 行的注释还是旧的（我想改注释，被沙箱拒绝，没有影响行为）。

## 清理

无残留 qcp/coqc/规则测试进程；本轮的 `r49exec_*` 等调试目录和前几轮遗留的 `rule_tests_*`、`xcexec_*`、`xcrun_*`、`r44*` 目录已清理（11-07 的旧文件我没有动）。

---

# 第 14 轮：rvv_ptr_lower v1.16（R48 三目里的条件解引用自增）

## 结论

**完成（待监督者复检）。** v1.16 在仓库的 v1.15（sha256 与我的 v1.15 工作副本相同，`93fa15c9…edaf7`）上实现了 R48，四项验收全部达成：(1) f32-maxpool 和 f32-argmaxpool 的 NEON 原版 A 用 `--isa neon`（默认配置）以及 `--isa neon --preprocessed --config config-neon-xc.json`（X-C 配置）生成，都是 **0 拒绝**；QCP 2.1.4 能解析两个 X-C 单元；原版与改写版在 qemu-aarch64（真 `arm_neon.h`）上差分，2970 个参数组合 × 3 个优化级别全部相同，篡改对照全部不同；(2) 规则夹具全集 441/441（v1.15 的 406 + R48 的 35）；(3) 变异 30/30 咬住（0 NO-BITE，0 INCOMPLETE）；(4) 回归相对 v1.15 只有这两个 kernel 变了（原来被 R23 拒绝，现在通过），其余 RVV/NEON 73 个、x86 29 组、HVX 五组、前几轮解锁的十个单元全部逐字节相同。

## 最终命令与结果

工作目录 `work/`；交付 `rvv_ptr_lower-v116/`（版本串 `rvv_ptr_lower 1.16.0`），基线 `rvv_ptr_lower-v115/`（未动）。

| 项 | 命令 | 结果 | 日志 |
|---|---|---|---|
| 验收 1a：默认配置 | `bash scratch/final116.sh`（内含 `scratch/run1.sh rvv_ptr_lower-v116 regress/neon-src/f32-maxpool.c v116/maxpool --isa neon` 与 argmaxpool） | maxpool `OK rewrites=30`（R48 16 + R29 8 + R23 4 + R15 2），argmaxpool `OK rewrites=12`（R48 8 + R23 2 + R15 2）；rc=0，0 拒绝；确定（两次输出 `diff -r` 相同）；幂等（对输出加 `--lowered-input`，rewrites=0）。v1.15 对这两个文件是 `REJECTED`（R23：dereference nested in a ConditionalOperator） | `logs/final116.out`、`v116/maxpool*`、`v116/argmax*` |
| 验收 1b：X-C 配置 | `bash scratch/xc116.sh`（用测试 shim `v116/xc/shim/arm_neon.h` 预处理，再 `--isa neon --preprocessed --config config-neon-xc.json`） | v1.15 `REJECTED`，v1.16 maxpool `OK rewrites=146`、argmaxpool `OK rewrites=147`，0 拒绝 | `logs/final116.out`、`v116/xc/o-*-v11[56]` |
| 验收 1c：QCP 解析 | `bash scratch/qcpparse116.sh`（单元 = X-C 的 `normalized.c` 加生成的 `proto.h`） | 两个单元 `qcp rc=0`，`Successfully finished symbolic execution`。**注意：`test_neon` 没有规格，QCP 只解析了函数体，没有生成 VC（0 VCs）** | `v116/qcp-parse/*/qcp.log` |
| 验收 1d：QCP 符号执行（小函数） | `bash scratch/qcpsym116.sh v116/qcp-sym`（`unit.c`：三个带规格的小函数，含 R48 输出形态的真、假两条分支，`data_at(input, float *, a)` 单元格） | `rc=0`，`Successfully finished symbolic execution`；16 个 VC，B1 扫描 0 个重复地址（`logs/b1-scan-v116.log`）。VC 本身没有证（只是确认符号执行能走过 `if/else`、未初始化指针声明和 `i += 1`） | `v116/qcp-sym/qcp.log` |
| 验收 1e：QEMU 差分 | `bash scratch/qemu116.sh`（zig clang 20.1.2 编 aarch64，真 `arm_neon.h`，`v116/qemu/drv.c`；原版 A vs v1.16 默认配置输出，`-O0/-O1/-O2`）；`bash scratch/qemu116.sh tamper` | 每个 kernel 每个优化级别 2970 例（池化元素 1..45、通道 1..11、像素 1..3、input_offset 0/8，随机数据含平局）：maxpool 与 argmaxpool 的 stdout **逐行相同**；篡改对照（第一处 R48 改写丢掉 `i += 1`）：maxpool 453 行、argmaxpool 2802 行不同 | `logs/qemu116.log`、`logs/qemu116-tamper.log` |
| 规则夹具全集 | `bash regress/rtfull116.sh`（33 个前缀块并行，每块独立 `--out`，开头 `rm -rf`） | **441/441 如预期**，33 块 rc=0，无 FAIL | `logs/rtfull116-*.log`、`logs/rtfull116-summary.log` |
| 变异（30 个） | `bash regress/mutants116.sh`（运行前断言每个 `old` 串恰好出现一次，每个变异指定非空的"必须失败"夹具列表） | **30 BITES / 0 NO-BITE / 0 INCOMPLETE**，`exit=0` | `logs/mutants116-final.log`、`regress/mutants116/mutants.json` |
| RVV 35 + NEON 40 回归 | `bash regress/reg116.sh`（内含 `regress/go.sh`，开头先 `rm -rf` 旧输出）；`compare116.py regress/out-v115 regress/out-v116 --depth=2 --expect-changed=neon/f32-maxpool,neon/f32-argmaxpool` | go.sh `exit=0`；**75 个目录，73 个逐字节相同，2 个预期变化（neon/f32-maxpool、neon/f32-argmaxpool），0 错误**；两个目录的变化是：`lowering.json`（含拒绝记录）和 `stdout.txt` 换成 `normalization.json`、`normalized.c` | `logs/regress-v116.log`、`logs/out-v116-vs-115.cmp` |
| x86 六组 | `x86/run_x86_116.sh`；`compare116.py x86/o115 x86/o116` | 29 个目录全部相同（比较时把 traceback 里的工具路径与行号归一，该日志里 `vabs-avx-pp` 在两版都是被拒绝的输入） | `logs/x86-run116.log`、`logs/x86-cmp116.log` |
| HVX 五组 | `bash hvx/regen116.sh` | 五组全部相同（5/5/4/4/2 个文件） | `logs/hvx-regen116.log` |
| 前几轮解锁的原版 | `bash scratch/unlocked116.sh`（v1.15 与 v1.16 并排） | W19 两个、W13、W26 SSE、W26 NEON tbl128（含 R47）、W15 HVX 与 AVX、vabs、W25、W09 共十个单元逐字节相同；maxpool/argmaxpool 四个运行（默认、X-C）v1.15 REJECTED、v1.16 OK（脚本里 `compare116.py` 没有传 `--expect-changed`，所以这四组打印 ERROR，那是预期的变化，不是错误） | `logs/unlocked116.log`、`unlocked116/` |

**B1 扫描：** 本轮 QCP 产出的 goal 只有 `v116/qcp-sym/gen`（16 个 VC）与两个解析单元（0 个 VC）：`python3 ../../w18-qcp-byvalue-audit/work/tools/scan_goal.py v116/qcp-sym/gen v116/qcp-parse/maxpool/gen v116/qcp-parse/argmaxpool/gen` → 16 VCs，92 个 LHS 点到原子，0 个重复地址 VC。NEON 一侧用 `config-neon-xc.json`（sha256 `df022550…cab7`，本轮未改）。

**X-C 单元的宿主差分：** X-C 的 NEON 单元不能对真实 `arm_neon.h` 编译（第 12 轮已记），所以 QEMU 差分用的是默认配置的输出。X-C 配置下 R48 的改写事件与默认配置相同（同一遍、同一代码）；X-C 单元由 QCP 解析确认。

## 修改清单

- **R48（`rvv_ptr_lower-v116/rvv_ptr_lower.py`，所有 ISA，在 R44 之后、R23 之前）：** 触发条件、改写、等价依据（C11 6.5.15p4、6.5.2.4）、拒绝条件见 README 的"v1.16：R48"一节。要点：候选 = 声明里初始化式的根是 `?:`、目标是指针类型、某个分支里有 `*p++` 形态的语句；必须在复合语句的直接子语句位置、单个声明符、目标无存储类、无顶层 const/volatile/restrict、声明头是纯文本；真分支恰为 `*cursor++`（后置、`++`、普通变量）；cursor 是非 volatile、非形参、无存储类的函数局部变量，地址未被取过，在整条语句里只出现一次；cond 与 fallback 只含变量/常量/字面量/算术比较逻辑运算/解引用/下标/成员访问/转换，不提到目标变量；所有部分来自主文件的朴素文本（宏、注释夹在中间一律拒绝）。改写为 `<声明头>;` 换行 `if (cond) { r = *cur; cur += 1; } else { r = fb; }`。开关 `enable_r48`（缺省开，不改任何 config 文件）。
- **顶层 const 目标：** `const float* const i1 = ...` 不能拆成声明加赋值而不丢掉 const（改写后不是合法 C，QCP 也不会接受），所以**拒绝**（按监督者"不能接受就拒绝"）。
- **夹具：** 新文件 `rule_tests_v116.py`（35 个：正例 4——同一程序在 neon/x86/rvv 配置下各一个，核对文本、期望输出 `1 111 1 / 2 121 2 / 3 321 3 / 4 321 3`，表格尾部紧接 PROT_NONE 页，所以假分支若读取 `*cur` 就崩溃，真假分支下 cursor 的值和读取的表项都与原程序一致；循环体与嵌套块里的第二个程序，含 `&&`/`||`/`!`、紧凑写法、非 const 目标，0..4 次迭代与两个 flag 值都与原程序对跑；控制 1——`enable_r48=false` 时仍被 R23 拒绝；拒绝 26（00–25）；"不处理"4——没有 `*p++` 的三目、赋值形式 `a = c ? *i++ : i0;`、带属性的声明、非指针目标，其中后三者仍由 R23 按原样拒绝）。`rule_tests.py` 加一行载入它。
- **变异：** `regress/mutants116.py`（30 个）：从不触发、开关被忽略、for 头里的声明被改写、多声明符被改写（声明符个数检查与 `;` 文本检查一起去掉）、带存储类的目标、顶层限定符、非指针目标成为候选（此时 R23 不再看到它，这个变异同时用到一个 R23 夹具）、真分支形状检查、前置自增、递减、成员游标、形参游标、static 游标、volatile 游标、取址游标、游标重复出现、假分支提到目标、条件提到 volatile、条件提到函数、条件里有自增、调用、赋值、宏的拒绝规则标签、注释夹在分支之间、声明头里的注释、缩进丢失、真分支不推进、假分支也推进、假分支也读取、条件不复制。
- **脚本：** `regress/compare116.py`（按输出目录逐个比较，`--expect-changed` 只允许指定目录变化）、`regress/reg116.sh`、`regress/rtfull116.sh`、`regress/mutants116.sh`、`x86/run_x86_116.sh`、`hvx/regen116.sh`、`scratch/unlocked116.sh`、`scratch/final116.sh`、`scratch/rt116.sh`、`scratch/xc116.sh`、`scratch/qcpparse116.sh`、`scratch/mkunit116.py`、`scratch/qcpsym116.sh`、`scratch/qemu116.sh`、`scratch/readme116.py`，测试材料 `v116/qemu/drv.c`、`v116/qcp-sym/unit.c`、`v116/xc/shim/arm_neon.h`（测试用 NEON shim，不属于工具）。

配置与文件 sha256（`logs/sha256-v116.txt`）：

- `rvv_ptr_lower-v116/rvv_ptr_lower.py` `d29766bf8ae049258a3d77700a5201c2350fca00d9009b1a6d34752c3b9dcae2`（`rvv_ptr_lower 1.16.0`）
- `config.json` `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`；`config-neon-xc.json` `df022550459d936238843b8c981519476e0b7921cd89a7f2abfcff6cf224fab7`（与 v1.15 相同）
- `README.zh-CN.md` `2663844e261640fe626ddaed99f3841a11f63fe2ede1cf636467c357af089e72`
- `rule_tests.py` `016562f6cf300f2fb0da787e9624284d5bda79ed8b632ab09c1dc7cc1ae29818`；`rule_tests_v116.py` `4fe41476194e85fd2b262e0ea4fe75a0ff2b7ab1766606f8e03bbbbbcd927102`
- `regress/mutants116.py` `09c9cf240829683fd7fd2cc682c6a9941c58f5dee3efb3dc08b20bae9a10d5c6`；`regress/compare116.py` `1fb06569c098fdd437c8a9f4ffbda355df9d8f9bb47452e75bdd5a8cf3797b59`；`regress/reg116.sh` `87139862…afae`；`regress/rtfull116.sh` `520d36a7…b489`（其余见 `logs/sha256-v116.txt`）
- 输入：`regress/neon-src/f32-maxpool.c` `c90b55ea…1fa5`（与 E1 的 `c05-maxpool/work/impl/f32-maxpool.A-neon.c` 同一哈希 `c90b55eac3dd217b87d0a05a10b1335852a6922e41d8b622fb0eb06c13ad42f5`），`regress/neon-src/f32-argmaxpool.c` `e1038b6c59a957e8d3faa014eef580b87ae4e79baf59c7a68bff4cdf8e0b1fa5`（与 `c07-argmaxpool/work/impl/f32-argmaxpool.A-neon.c` 同哈希）；X-C 预处理单元 `v116/xc/maxpool.i.c` `81dfc1af…efae2`，`v116/xc/argmaxpool.i.c` `c9365d8f…8c4`
- 输出：`v116/maxpool/f32-maxpool.normalized.c` `58a472e57c57498a5c9da74ef8d5d3f15e45a5b63ccb6eb697933014dd20997b`，`v116/argmax/f32-argmaxpool.normalized.c` `3fceeb94ca309c49ba3ebb96f4a42b4cac42124544f4b672d1b76b94d99fdbf0`

## 发现的问题与限制

- **QCP 缺陷/限制（本轮观察，非 R48 引入）：** (1) `PtrArray::full(input, 3, L)` 的 `*i` 读取在 QCP 2.1.4 里没有内建支持（"cannot read memory through this pointer because the current assertion does not prove readable memory"），需要共享库的 strategies（旧 argmaxpool 包的 shim 里有）；(2) 同一个函数里 `i` 经 `i += 1` 两次之后读 `*i`，QCP 把偏移写成 `pointer_offset(input, 1 + 1, 8, ...)`，与规格里的 `input + 2` 不会自动对上，需要证明里补一条算术引理；(3) 标注里的类型不能写 `const float *`（语法错误），要写 `float *`。这三点只影响后续写规格和证明，不影响规则本身。
- **QCP 只验证了解析与小函数的符号执行，没有对整个 `test_neon` 做带规格的符号执行**（需要完整的 NEON 合同库与归纳不变式，属于 E1 的证明工作，不在本轮范围）。两个单元的 QCP 解析确认了 if/else、未初始化指针声明和 `i += 1` 这些构造被前端接受；小函数的符号执行确认了这些构造能被符号执行引擎走过（真分支读取单元格，假分支不读）。
- **R48 的候选范围：** 目标必须是指针类型；整数目标等（`int v = c ? *p++ : 0;`）不是候选，由 R23 照旧拒绝。带属性的声明（`... __attribute__((unused)) = ...`）不被识别（clang 把属性作为 VarDecl 的最后一个子节点），也由 R23 拒绝。赋值形式 `a = c ? *i++ : i0;` 不是 R48 的形态，R23 拒绝。
- **三个既有 R23 夹具曾被 R48 抢先拒绝：** 第一版把"条件初始化式里有 `*p++` 的整数目标"也当候选，R23 的三个拒绝夹具（`R23 rejected: conditional operator arm`、`R23b rejected: both arms ...`、`R23b rejected: call argument inside a conditional arm`）的拒绝规则标签变成 R48，全集 51/54。改为"非指针目标不是候选"，这三个夹具恢复原样（不改它们的期望），R48 加一个"非指针目标仍由 R23 拒绝"的夹具。
- **没有变异覆盖的防御性检查：** (a) cursor 在 `decls` 里找不到（全局变量）的分支：全局游标夹具存在（拒绝 16），但把该检查单独去掉会让后面的 `cd.get` 抛异常，我没有为它写变异；(b) `s_s < c_s <= ... <= s_e` 的次序检查：不可达；(c) 候选识别里"某分支里有自增解引用"之外的形态（自增只在条件里）：不是候选，由 R23 拒绝。(d) 变异"真分支形状检查"和"成员游标"通过抛异常（解包失败）咬住，不是通过干净的拒绝。
- **R48 对 R23 的现有拒绝原因有影响：** 凡是"声明里初始化式的根是 `?:`、目标是指针、某分支里有 `*p++` 形态"但不满足 R48 形态的语句，拒绝标签现在是 R48（原来是 R23），原因更具体。回归里没有这样的文件（只有这两个 kernel 触发，且两个都满足形态）。

## 决策项（需要监督者裁定）

1. **顶层 const 目标一律拒绝**（`T *const r = c ? *p++ : q;`）：按监督者的"不能接受就拒绝"，因为拆成声明加赋值必然丢掉 const。若 E1 的某个 kernel 需要，需要另外的规则（例如保留 `const` 而把赋值写成嵌套初始化）。
2. **R48 对所有 ISA 生效**（R23 本来就对所有 ISA 生效），不只 NEON；x86/RVV/HVX 回归没有变化。
3. **候选范围只有"指针目标的声明初始化式"**：赋值形式和非指针目标仍由 R23 拒绝。若 E1 还需要这两种，请单独提需求。
4. **cond 与 fallback 的"无副作用"判定是白名单**（变量、字面量、算术/比较/逻辑运算、解引用、下标、成员访问、转换）：调用（含函数指针调用）、赋值、自增自减、volatile 一律拒绝。解引用允许（读内存不是副作用）；`&&`/`||` 允许（它们在 cond 里短路，改写后仍在 `if` 条件里同样短路）。
5. **QCP 证据的范围**（见上）：解析 + 小函数符号执行，不是整核。

## 重试与返工

- 第一版 R48 的 QEMU 与 X-C 材料是在去掉冗余检查之前生成的；去冗余后（真分支 `len(ss) != 1`、`s0[0] is not t`、cursor 的指针类型检查、`sites(cond/fb)` 检查、forbidden 里的 cursor）与"非指针目标不是候选"之后，**全部重新生成并重跑**（`scratch/final116.sh`），上表是最终运行，所有证据日志的时间都晚于最后一次改动工具与夹具的 04:04。
- 夹具第一版：本地 `static int val[...]` 被 R17 拒绝（改全局数组）；rvv 配置不支持 `--preprocessed`（rvv 夹具用 `pre=False`）；R23 事件数是每个站点 2 个编辑（我先写成 1）；带属性的声明不是 R48 候选（改为"不处理"夹具）。
- 第一次完整变异运行：26 BITES + 3 NO-BITE：volatile 游标夹具里游标是形参（先被"不是普通局部变量"拦下，遮蔽了 volatile 检查），改成局部；"条件里的调用"夹具调用的是函数名（被"不是变量"检查遮蔽），改成函数指针；"非指针目标"夹具里的指针是形参（遮蔽），改成局部。三者在夹具修好后重新用 `regress/mutants116.py` 子集确认咬住，之后又整体重跑完整变异。
- 第一次全集运行：R23 块 51/54（三个 R23 夹具被 R48 抢先拒绝，见上），改规则的候选范围后全集重跑 441/441。
- 误操作：为复制 `scratch/rt115.sh` 时我用 `sed -i` 就地改了它，立即用反向替换还原，哈希与第 13 轮记录的 `060802b1…87dbe204` 相同，另存 `scratch/rt116.sh`。
- 过程性：沙箱拒绝带 `&&`/`;` 的复合命令和 `$VAR`，改成脚本文件与单条命令。

## 清理

无残留 qcp/coqc/规则测试进程；本轮的 `r48exec_*` 等调试目录和前几轮遗留的 `rule_tests_*`、`xcexec_*`、`xcrun_*`、`r44*` 目录已清理（11-07 的旧文件我没有动）。

---

# 第 13 轮：rvv_ptr_lower v1.15（R47 未初始化向量局部变量）

## 结论

**完成（待监督者复检）。** v1.15 在仓库的 v1.14（sha256 与我的 v1.14 工作副本相同，`6c77a19e…fedd3`）上实现了 MSG-14 的 R47，四项验收全部达成：(1) W26 `x32-transposec-4x4-aarch64-neon-tbl128.c` 用 `--isa neon --preprocessed --config config-neon-xc.json` 生成，**0 拒绝，只在 `v_3` 处插入一次 `qcpo_vindet_u8x16(&v_3);`**（输出与 v1.14 相比只多这一行）；(2) 规则夹具全集 406/406 如预期（v1.14 的 388 + R47 的 18）；(3) 变异 22/22 咬住（0 NO-BITE，0 INCOMPLETE）；(4) 回归相对 v1.14 只差版本号（RVV、NEON、X-C、HVX 共 307 + 5 组 HVX 文件逐字节相同；x86 88 个文件相同，1 个是日志里的工具路径与行号），唯一的内容差异是 W26 NEON 单元的 R47 事件。**R47 是建模假设，不是等价改写**，README 的规则说明已如实写明（C11 6.3.2.1p2 下该读取可能是 UB）。

## 最终命令与结果

工作目录 `work/`；交付 `rvv_ptr_lower-v115/`（版本串 `rvv_ptr_lower 1.15.0`），基线 `rvv_ptr_lower-v114/`（未动）。

| 项 | 命令 | 结果 | 日志 |
|---|---|---|---|
| 验收 1：W26 真实 NEON 单元 | `bash scratch/run1.sh rvv_ptr_lower-v115 v114/c2-pre/w26.i.c v115/w26 --isa neon --preprocessed --config rvv_ptr_lower-v115/config-neon-xc.json` | `OK w26.i.c isa=neon rewrites=94`（v1.14 是 93），rc=0，**0 拒绝**；唯一的 R47 事件在第 103 行，`\n      qcpo_vindet_u8x16(&v_3);`；`diff v114/f114-w26/w26.i.normalized.c v115/w26/w26.i.normalized.c` 只多这一行 | `v115/w26.log`、`v115/w26/` |
| 确定性与幂等 | 同一命令再跑一次（`v115/w26-2`，`diff -r` 相同）；对输出加 `--lowered-input` 重跑（`v115/w26-idem`） | 确定；幂等（rewrites=0，输出逐字节相同） | `v115/w26-idem.log` |
| 规则夹具全集 | `bash regress/rtfull115.sh`（32 个前缀块并行，每块独立 `--out`，开头 `rm -rf`） | **406/406 如预期**，32 块 rc=0，无 FAIL | `logs/rtfull115-*.log`、`logs/rtfull115-summary.log` |
| 变异（22 个） | `bash regress/mutants115.sh`（运行前断言每个 `old` 串恰好出现一次，每个变异指定非空的"必须失败"夹具列表，超时标 INCOMPLETE） | **22 BITES / 0 NO-BITE / 0 INCOMPLETE**，`exit=0` | `logs/mutants115-final.log`、`regress/mutants115/mutants.json` |
| RVV 35 + NEON 40 回归 | `bash regress/reg115.sh`（内含 `regress/go.sh`，开头先 `rm -rf` 旧输出）；`python3 regress/compare115.py regress/out-v114 regress/out-v115` | go.sh `exit=0`；**identical_files=307 different=0 extra=0**（含 X-C 的 NEON 输出） | `logs/regress-v115.log`、`logs/out-v115-vs-114.cmp` |
| x86 六组 | `x86/run_x86_115.sh`；`compare115.py x86/o114 x86/o115` | 全部确定、幂等；identical=88，1 个 `DIFF-TEXT vabs-avx-pp-idem.log`：该输入在 v1.14 和 v1.15 下都被拒绝（`FileNotFoundError`），差异只是 traceback 里的工具路径和行号（`diff` 逐行核对过） | `logs/x86-run115.log`、`logs/x86-cmp115.log` |
| HVX 五组 | `bash hvx/regen115.sh` | 五组对 v1.14 全部 `different=0 extra=0`（identical 5/5/4/4/2） | `logs/hvx-regen115.log` |
| 前几轮解锁的原版与 W25/W09 | `bash scratch/unlocked115.sh`（v1.14 与 v1.15 并排，每对用 `compare115.py`） | 十个单元（W19 两个、W13、W26 SSE、W15 HVX 与 AVX、vabs、W25、W09）v1.14 与 v1.15 **逐字节相同**；只有 W26 NEON 有差异，且全是 R47 行（`.normalized.c` 1 行，host 头 2 行，proto 头 4 行，两个 json 只多 R47 事件、`xc.vindet` 和输出哈希） | `logs/unlocked115.log`、`unlocked115/` |

**B1 扫描：** 本轮没有产出新的 QCP VC，不适用 `scan_goal.py`。W26 在其目录里已用手工插入的同一个调用（`uneon_d.c`，与工具输出相同的位置与合同文本）做过整核符号执行。NEON 一侧用 `config-neon-xc.json`（sha256 `df022550…cab7`，本轮未改）。

**宿主差分的范围：** NEON X-C 单元不能对真实 `arm_neon.h` 编译（第 12 轮已记），所以 W26 单元没有 QEMU 差分。R47 的宿主侧证据是夹具：NEON 夹具用迷你向量词汇表在 gcc `-O0` 下与原程序对跑，x86 夹具用真实 `immintrin.h` 在 AVX2 下对跑（带 `-DQCP_XC_ALIASCHECK`），输出相同。夹具只通过 `& 0` 读取不确定值，输出不依赖它。宿主实现 `#define qcpo_vindet_<T>(r) ((void)(r))` 不改对象，所以与原程序读到同一份垃圾值。

## 修改清单

- **R47（`rvv_ptr_lower-v115/rvv_ptr_lower.py`，X-C 内，x86 与 NEON）：** 触发条件、拒绝条件、元素类型与合同表、产出物见 README 的"v1.15：R47"一节。要点：向量局部变量、单个声明符、无初始化式、非 static/extern；按求值顺序（赋值的右侧先于左侧）排最前的引用是读取；第一次读取在声明所在块的直接子语句里，路径只经过调用、隐式转换、括号、声明初始化、返回、普通赋值的右侧；变量其他引用只能是整体读取或整体赋值。在声明之后插入 `\n<缩进>qcpo_vindet_<元素类型><lane 数>(&v);`。产出：宿主头里的空宏、`*.proto.h` 里的原型与合同注释、`lowering.json` 的 `xc.vindet`（只有触发时才有，所以没有 R47 事件的输出与 v1.14 完全相同）。开关 `enable_r47`（缺省开，不改任何 config 文件）。
- **夹具：** 新文件 `rule_tests_v115.py`（18 个：正例 3、"不处理"3、关闭开关 1、NEON 拒绝 00–09、x86 正例与拒绝 10；其中"不处理"含"首次写入在先（含条件写入）""标量""带初始化式并取址（由 X-C 的 R31 拒绝，不是 R47）"）。`rule_tests.py` 加一行载入它。
- **一个旧夹具的期望变了（相对 v1.14）：** `R44 positive (neon, X-C on, neon-xc config)`（`rule_tests_v114b.py`）。它的源码里外层 tuple 的 `val[3]` 从未赋值，R44 之后的 `v_3` 现在得到一次 R47 调用。夹具改为断言恰好一次、位置在声明之后，宿主侧补一个空函数。第一次全集运行抓到这个失败（R44 块 20/21），修后重跑全集 406/406。
- **变异：** `regress/mutants115.py`（22 个）：从不触发、开关被忽略、首次引用种类不查、赋值右侧不先求值、其他用法被放行、宏体读取被放行、控制流/嵌套块被放行（语句种类检查与路径白名单一起去掉）、`?:` 被放行、非 `=` 运算符被放行、标量被当候选、带初始化式被当候选、u32 数组族错、lane 数差一、x86 整数寄存器被给了 lane 类型、half-float 被放行、插入在声明之前、名字冲突不查、宿主宏缺失、原型缺失、合同 Ensure 丢长度、`lowering.json` 记录缺失、站点计数错。
- **脚本：** `regress/compare115.py`（只允许 R47 差异）、`regress/reg115.sh`、`regress/rtfull115.sh`、`regress/mutants115.sh`、`x86/run_x86_115.sh`、`hvx/regen115.sh`、`scratch/unlocked115.sh`、`scratch/rt115.sh`、`scratch/readme115.py`。

配置与文件 sha256（`logs/sha256-v115.txt`）：

- `rvv_ptr_lower-v115/rvv_ptr_lower.py` `93fa15c972378864846e036f61509520cf56819d6cdc75ce3d3b3cc4380edaf7`（`rvv_ptr_lower 1.15.0`）
- `config.json` `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`；`config-neon-xc.json` `df022550459d936238843b8c981519476e0b7921cd89a7f2abfcff6cf224fab7`（两者与 v1.14 相同）
- `README.zh-CN.md` `597150b6f17bceea450b7d13cd4b8795386ab9ff6fbba72e11b5d43a547cad7a`
- `rule_tests.py` `dc2820b6cc0428bcc833c43f41f4990d896f59e53313f6452b4088e35b0b7487`；`rule_tests_v115.py` `b3736358196c50f90e9cf50585ecec92f70829b0dd4c193e9472a69aa138811d`；`rule_tests_v114b.py` `262c078b0c64b2e6246c3b16a81fc0a822d85a9b48496c119c9abad9da2fd8e4`
- `regress/mutants115.py` `a8a7968a3d724caf69ed43ee222bbb3168bc6f5f9907928888c1d0990e6bedc3`；`regress/compare115.py` `7a587ddeb5620e679f624b9324abe8a3f8c040fa261e801eb254085d4ff283d6`；`regress/reg115.sh` `5692e2b2…cc6b`；`regress/rtfull115.sh` `3afe71fd…030a`（其余见 `logs/sha256-v115.txt`）
- W26 输入 `v114/c2-pre/w26.i.c` `41689f55eac82345874160048f43b1bcba4bded451f54af25f65ec3cc6fb514f`；输出 `v115/w26/w26.i.normalized.c` `1b4bc4ac8b2a8fa66eb289921abb0b426d5d3b77e854bf91e5fc87e333d3ea52`，`qcp_neon_ptr_ops.proto.h` `aaa500308097fa8800804722c85bf2e35ebc75a415db58fb70f949d58abc42db`；v1.14 的对照输出 `v114/f114-w26/w26.i.normalized.c` `28ee5cbd963bcbd7f31523b2da78d508f1dfb98b8612b920b7818c0acc6add31`

## 发现的问题与限制

- **QCP 缺陷（沿用 W26 的发现，本轮未产出新的 QCP 现象）：** 当合同要求 `UCharArray::full(a3->s,16,T3)` 而调用者只有 `UndefStructPreduint8x16_t(v_3)` 时，QCP 报 `Cannot derive the precondition`；Require 里写 `(F==1 && full) || (F==0 && undef_full)` 或顶层 `||` 时 QCP 只取第一个分支（`0 == 1`）。这正是 R47 要绕开的现象，复现在 W26 的 `scratch/repro_val3/`。
- **R47 的语义不是等价改写。** 严格按 C11 6.3.2.1p2，这个读取对地址从未被取过的自动变量可能是 UB；R47 把它建模为"取某个任意值"。使用它得到的证明，其结论依赖这个假设，应记入 ledger 的建模假设一栏。`unsigned char` 没有陷阱表示，所以读取只会给出 [0,256) 的某个值（C11 6.2.6.1p5、6.7.9p10）；但这个论证只说明"该字节对象有某个值"，不能消除 6.3.2.1p2 的 UB；对其他 lane 类型（如 `float`，按比特 lane 建模）我没有做类似的标准论证，只是沿用同一个建模假设。
- **R47 不做明确赋值分析（已知限制）：** 第一次出现是条件写入、之后又读取的变量（`T v; if (c) v = ..; use(v);`）按"首次引用是写入"处理，保持原样，不拒绝也不插入；QCP 仍会在读取处失败，不会被悄悄接受。读取在循环里或控制流里的变量被拒绝。夹具 "R47 not applied: a local whose first reference is a write" 固定了这个行为。
- **合同库不由工具维护：** 工具只在 `proto.h` 的注释和 `lowering.json` 的 `xc.vindet` 里给出合同文本（与 W26 `contracts/neon/neon_xc.h` 里的 `qcpo_vindet_u8x16` 逐字相同）。x86 浮点寄存器的 lane 用比特 lane：f32 → `UIntArray`，f64 → `UInt64Array`；这是按 QCP-001 的约定，与个别历史合同（如 W14 的 `FloatArray`）不同，库维护者需要对齐。
- **x86 整数寄存器（`__m128i`/`__m256i`/`__m512i`）被拒绝：** C 类型里没有 lane 类型，工具不猜；如果某个 kernel 需要，请监督者给出 lane 类型的约定（或者允许在配置里写一张表），我再放开。
- **没有变异覆盖的防御性检查：** (a) 候选声明的 `static/extern/thread_local` 与"多个声明符"检查：R42 先拆多声明符、X-C 的 `shape_of` 先拒绝 static，行为上不可区分，没有变异；(b) `idx is None` 的"找不到语句"分支不可达；(c) 同一个操作名对应两种向量类型的冲突检查（x86 与 NEON 不会出现在同一单元里）；(d) 路径检查里 `BinaryOperator` 的"必须是赋值右侧"部分。(e) R47 的"语句种类"检查与路径白名单互相冗余（IfStmt 等不在白名单里），所以变异把两者一起去掉才咬住；保留前者是为了更清楚的拒绝原因。
- **R47 变异的耗时：** 22 个变异并行，每个跑 18 个夹具，约 40 分钟（负载下）；不再有第 12 轮那种超时。

## 决策项（需要监督者裁定）

1. **R47 是建模假设，请确认这样记入 ledger：** 使用 R47 的包（W26 NEON）在"建模假设"里写明"未初始化向量局部变量的读取取任意值（C11 6.3.2.1p2 下源程序该读取可能是 UB）"。
2. **R47 对第一次出现是条件写入的变量不处理也不拒绝**（见上，已知限制）。如果希望更保守（凡"可能未初始化读取"一律拒绝），需要做明确赋值分析，我建议不做：它会拒绝大量与本问题无关的已有单元，且 QCP 本来会在读取处失败。
3. **x86 整数寄存器的 lane 类型**（见上）。
4. **x86/NEON 的浮点 lane 数组族用比特 lane（`UInt`/`UInt64`）**，需要合同库维护者对齐。
5. **旧夹具期望的改变**（R44 X-C 正例多一次 R47 调用）：这是 R47 的预期副作用，不是回归。

## 重试与返工

- 第一版夹具文件用了 `pre=False`，NEON 迷你词汇表与真实 `arm_neon.h` 冲突，所有 NEON 夹具 PARSE 失败；改为预处理夹具（`pre` 缺省）。x86 夹具的局部变量名 `r` 与 `xfx` 模板冲突，改名；逗号表达式替换了原来无法解析的"向量运算符"拒绝夹具。
- 宿主差分的第一版没有给 `gen_xc_header` 传 `vindet`，所以编译失败，夹具不过；改成传入并为 NEON 补 `qcp_copy_uint32x4_t`。
- 第一次完整变异运行：21 BITES + 1 NO-BITE（"带初始化式被当候选"）。原因：被取址的带初始化式变量，其第一次引用是 `&v`，被"首引用种类"检查先拦下，变异被遮蔽。把夹具改成"先读后取址"，该变异咬住。
- 第一次全集运行：R44 块 20/21（R44 X-C 正例期望变了，见上），修夹具后全集重跑 406/406；变异在改夹具后重新完整运行（上面的结果是最终运行，晚于最后一次夹具修改）。
- 过程性：沙箱拒绝带 `&&`/`;` 的复合命令，改成脚本文件与单条命令。

## 清理

无残留 qcp/coqc/规则测试进程；`/tmp/vk-w05-tool-v15/claude-2069/` 下本轮的 `r47exec_*`、`r47x86_*`、`rule_tests_*`、`xcexec_*`、`xcrun_*`、`r44*` 等调试目录已清理（剩下的是 11-07 的旧文件，我没有动）。

---

# 第 12 轮：rvv_ptr_lower v1.14（R46 宏嵌套定位、R45 函数内 static 表、R44 NEON tuple 局部、R43 `-0.0f`）

## 结论

**完成（待监督者复检）。** v1.14 在我的 v1.13 上按 R46、R45、R44、R43 的顺序实现了 MSG-12 的四条规则，四项验收全部达成：W25 qs8-vadd AVX2 mul32 `--isa x86` 0 拒绝；W09 velu AVX2 单元通过 QCP 符号执行（"Successfully finished symbolic execution"，B1 扫描 0 个重复地址 VC）；W26 `x32-transposec-4x4-aarch64-neon-tbl128.c` 0 拒绝；W15 vcopysign 的 `-0.0f` 不再需要 check.py 的 sed（G6）。规则夹具 388/388 如预期；变异 34/34 咬住（0 NO-BITE，0 INCOMPLETE）；回归相对 v1.13 只有预期差异（RVV 35 + NEON 40 的 307 个输出文件逐字节相同；HVX 五组相同；x86 只有 R45 对 velu 的差异和一个路径日志差异）。HVX X-C 按计划留给 v1.15。

## 最终命令与结果

工作目录 `work/`；工具副本 `rvv_ptr_lower-v114/`，基线 `rvv_ptr_lower-v113/`（未动）。

| 项 | 命令 | 结果 | 日志 |
|---|---|---|---|
| 规则夹具全集 | `bash regress/rtfull114.sh`（31 个前缀块并行，每块独立 `--out`） | **388/388 如预期**，31 块 rc=0 | `logs/rtfull114-*.log`、`logs/rtfull114-summary.log` |
| 变异（34 个） | `bash scratch/launchmut.sh`（`regress/mutants114.py`，运行前断言每个 `old` 串恰好出现一次，每个变异指定非空的"必须失败"夹具列表） | **34 BITES / 0 NO-BITE / 0 INCOMPLETE**，`exit=0` | `logs/mutants114-final.log`（= `logs/mutants114.log`）、`regress/mutants114/mutants.json` |
| RVV 35 + NEON 40 回归 | `bash regress/reg114.sh`（内含 `regress/go.sh`，开头先 `rm -rf` 旧输出）；`python3 regress/compare114.py regress/out-v113 regress/out-v114` | go.sh `exit=0`；**identical_files=307 different=0 extra=0** | `logs/regress-v114.log`、`logs/out-v114-vs-113.cmp` |
| x86 六组 | `x86/run_x86_114.sh`；`compare114.py x86/o113 x86/o114` | 全部 rc=0、确定性、幂等；identical=78，**11 个差异**，全部可解释（见下） | `logs/x86-run114.log`、`logs/x86-cmp114.log` |
| HVX 五组 | `bash hvx/regen114.sh` | 五组对 v1.13 全部 `different=0 extra=0`（identical 5/5/4/4/2） | `logs/hvx-regen114.log` |
| 解锁的原版 | `bash scratch/unlocked114.sh`（v1.13 与 v1.14 并排，输入沿用 v1.13 轮） | 16 次运行全部 rc=0、0 拒绝；计数变化见下 | `logs/unlocked114.log`、`unlocked114/` |
| W25/W09 宿主差分 | `bash scratch/final114.sh` 内 `scratch/diff114.sh`；`... tamper` | W25 每个优化级别 32000 例、W09 140000 例（`-O0/-O2/-O3`），**0 不一致**；篡改对照 W25 11868、W09 46487 例不一致（`rc=1`） | `logs/diff114.log`、`logs/diff114-tamper.log` |
| W26 宿主差分 | `scratch/diff114w26.sh`；`... tamper` | `-O0/-O2` 各 56413 例：R44 前 = R44 后 = SSE kernel，三方输出逐行一致；已知的 9 个 `block_width=0` 失败（见 W26 的 `[VEKTO-C-候选]`）三方相同；篡改对照 52061 例不一致 | `logs/diff114w26.log`、`logs/diff114w26-tamper.log` |
| W09 QCP 符号执行 | `scratch/w09qcp/`（W09 的 `gen_units_x86.py` + `mk.py` 生成 `kflat.c`，`qcp` 在 `prlimit` 与 `timeout` 下运行） | "Successfully finished symbolic execution" | `logs/r45-qcp/qcp.log`，`scratch/w09qcp/ue/qcp.log` |
| B1 扫描 | `python3 ../../w18-qcp-byvalue-audit/work/tools/scan_goal.py scratch/w09qcp/ue/kflat_goal.v` | **398 VCs，2016 个 LHS 点到原子，0 个重复地址 VC** | `logs/b1-scan-w09.log` |

**x86 差异的解释（11 个）：** 10 个是 W09 velu 单元（`velu-avx2-lut4`、`-2`、`-idem` 各三个文件）：R45 把函数内的 `static const float table[8]` 提到文件级并改名，这正是规则的预期输出，`diff` 只有表声明、一条空行和一处引用（见"R45 与 `r33_standin.py` 的对照"）；1 个是 `vabs-avx-pp-idem.log`，在 v1.13 里同样是该输入被拒绝（`FileNotFoundError`），差异只是日志里的路径与行号。

**RVV/NEON/HVX 与 R43 的关系：** 回归里 RVV 和 NEON 输出字节相同，因为这些源文件没有无数字的 `N.f` 字面量；W15 HVX 与 AVX 单元有 `-0.f`，所以改变（下节）。

## 解锁的原版（0 拒绝）

| 来源 | v1.13 | v1.14 |
|---|---|---|
| W25 `qs8-vadd-minmax-avx2-mul32-ld64-u16.c`，`--isa x86` | REJECTED（R29 嵌套宏） | **OK，0 拒绝**（rewrites=103） |
| W09 `f32-velu-avx2-rr1-lut4-p4-perm-u32.c`，`--isa x86` | OK 但 QCP 报 "Unsupported array initializer" | **OK**（rewrites=294）；QCP 符号执行通过 |
| W26 `x32-transposec-4x4-aarch64-neon-tbl128.c`（`--isa neon --preprocessed --config config-neon-xc.json`） | REJECTED（tuple 局部） | **OK，0 拒绝**（rewrites=93；不加 X-C 配置 30） |
| W15 HVX u32 / HVX 全部入口 / AVX 预处理单元 | 19 / 97 / 5391 | 20 / 101 / 5392（见下） |
| W19 plain / 预处理，W13，W26 SSE，vabs AVX | 174 / 5525 / 134 / 68 / 5361 | 不变 |

**W15 计数增加全部是 R43：** HVX u32 +1、全部入口 +4、AVX +1，都是 `rule: R43`（`0.f` → `0.0f`）。`unlocked114/w15h-v113` 与 `w15h-v114` 对比：lowered.c 只有一行不同（`-0.f` → `-0.0f`），json 只多一条 R43 事件和计数 `R43: 1`；`scratch/ruledelta.sh` 对 `w15hall` 的逐规则计数差：`{'R43': 4}`，其他规则不变。AVX 单元同理（一条 R43 事件，一处 `-0.f` → `-0.0f`）。**G6 验收：** 输出里 `-0.0f` 已是十进制字面量；QCP 把 `-0.0f` 解析成负零，不再生成 `(0.)`，所以 check.py 的 sed 不再需要。

## 修改清单

规则（依据与代码位置见 README 的 v1.14 一节）：

- **R46（所有 ISA）：** 修 `make_nested` 在"宏参数里嵌套函数式宏"时对嵌套宏展开的定位：按名字与次序定位，对参数 token 做区间校验，`pending` 计数器每定位一个嵌套宏就减一；定位不到（次序超出或区间校验失败）则拒绝并写原因。名字解析不出来、不是已知宏、没有外层宏时保持沉默（宏体里的宏节点走同一条路径）。R46 对所有 ISA 生效，因此四个 v1.13 夹具的期望变了（见"预期的夹具变化"）。
- **R45（x86 + 其他 ISA 的 float/double）：** 函数内 `static const float/double NAME[N] = {…}` → 文件级 `static const T qcp_<函数>_<NAME>[N] = {…}`；去掉开头的 `XNN_ALIGN(n)` 和初始化式末尾的逗号；引用全部改名；复用 `static_escape_check`（地址逃逸则拒绝）。其他元素类型仍归 R17。开关 `enable_r45`。依据：QCP 2.1.4 不能解析函数内的 float 数组、`XNN_ALIGN`/`__attribute__` 和初始化式的尾逗号；对象的值和存储期不变（static const 且只读），所以重命名上移不改变语义。
- **R44（NEON）：** 未初始化的 NEON tuple 局部 `uint8x16x4_t v;` 拆成 N 个分量局部 `v_0..v_3`，`v.val[k]` → `v_k`（k 必须是字面量常数，范围内）；整体传给查表 intrinsic（在主文件里有原型）的调用展开为 N 个实参，并改写原型。候选条件是该变量被整体传给一个主文件里有原型的查表 intrinsic（`passed_to_lookup`），其余 tuple 局部一律不碰（见"决策项"）。`gen_xc_header` 对拆开的查表调用重组 tuple（`vqtbx` 的回退向量放最前），宿主头文件才能对真实 `arm_neon.h` 编译。
- **R43（所有 ISA）：** 没有数字的浮点字面量 `N.f` 补成 `N.0f`（`-0.f` → `-0.0f`），与 R28 同一遍访问、同一套位置去重。依据：QCP 把 `-0.f` 打印成 `(0.)`，Coq 报 "Lexer: Undefined token"；补 `.0` 后是负零字面量，位型不变（按 IEEE-754 字面量解析规则，`-0.0f` 与 `-0.f` 是同一个 token 值）。

配置与文件 sha256（`logs/sha256-v114-final.txt`）：

- `rvv_ptr_lower-v114/rvv_ptr_lower.py` `6c77a19e228a2aa81c48b4f7a8b389049a0a22391b25d9390ef63ff90e5fedd3`（版本串 `rvv_ptr_lower 1.14.0`）
- `config.json` `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`；`config-neon-xc.json` `df022550459d936238843b8c981519476e0b7921cd89a7f2abfcff6cf224fab7`
- `README.zh-CN.md` `4deb0beeb5b891e367f94273db5cd718c4641c2ee6212162308133d3c5066982`
- `rule_tests.py` `4300ac4c8ed11c3a3f5445b17fc6e85b45aa7e3ff98635b3a15dad61241c1b8f`；`rule_tests_v114.py`（新）`6ab49328b7a4eba24ea6148fe4cf4088a0f55037e6752e4ce02bebf037bae405`；`rule_tests_v114b.py`（新）`10bb13e7352f6e1d4bd51deb457d6da21cc20c743e736f3dbcbe2631c9c7873b`
- `r41_table_dump.py` `b7dc6fe3a6ef28f831c1cb23599d479f8617bda7f8a7a9cec85607ca6eabd566`；本次生成的 `logs/r41-table.json` `8ffd513898d6e71b12f08b1945fd446240d660a57b7411e8b44e9861e88c7e54`（头文件目录与关键头文件的 sha256 在 README 的"R41 表的重放"）
- `regress/mutants114.py` `ee4088f35aa3ec76cf278b48702702ed08c5481e23ed5594a60f40d8e372fcd1`；`regress/reg114.sh` `e438d0dbb66407a5a442c10c7596a139589f2f2920542e21b2fba6bb2d819321`；`regress/compare114.py` `3489ebee4cb4096ce7eedf7bedccfd823b994189f7fbb110eda3c88d568c259c`
- `scratch/final114.sh` `e2347e8e2fdf6afd57d8e088798ed94476f6af57788c8cea1efeb87bc4de6d4d`；`scratch/diff114.sh` `fddd24b758a439ec081eebdb35071f5e9ef441fb6ceecc359b6f7e55749ff457`；`scratch/diff114w26.sh` `dfb841999c7744d8fcbf6268c57c16472ba0d5e69864656e4a8fb6323a2cc238`；`scratch/unlocked114.sh` `2caefb94794f36812eee1c537222c8f0f5cacbe553d83cae156534e489f2314c`；`scratch/mutsub.sh` `e2eacc05994b6784833a658c9d46dd07492a2c81878aea888a5e8aa002ff2e00`
- 宿主差分用到的输入：W09 原版 `f32-velu-avx2-rr1-lut4-p4-perm-u32.c` `70a7140b7227b7e139555ca9c273d549f42c00599d34ed3400f6fd184f4a1350`；R45 之后的输出 `84f7b82c44fe911cc5697c90890796b2a2d95db6d685d6c7d01e91cc13f226c6`；QCP 用的 `scratch/w09qcp/ue/kflat.c` `dae0a567cdb9ce30025cee97065a354cfedaa6f9a828ccbe04c22c4beb8710cd`，`kflat_goal.v` `39568a20ba6072528d3814565ded3be8254ed3ff5d71bf057176eb0ee3675bf1`

**每条规则的夹具和变异：** 新夹具（含替换的）在 `rule_tests_v114.py`（R46、R45）和 `rule_tests_v114b.py`（R44、R43）；每条规则有正例、拒绝夹具、"不处理"（原样保留）夹具和关闭开关的对照。34 个变异：R46 6、R45 10、R44 14、R43 4，每个都用预先指定的非空夹具列表要求"这些夹具必须失败"。几个变异必须把互相冗余的检查一并去掉才咬住（见"发现的问题与限制"）。

**预期的夹具变化（相对 v1.13）：**

1. 四个 v1.13 夹具原本期望"拒绝"，R46 让它们能提升了，期望改为提升，夹具名后缀写明：`R29 positive (neon) 10`、`R29 not applied (neon)`、`R30 rejected 07`、`X-C rejected 26`。
2. R17 的 x86 正对照夹具：原来靠函数内 float 表触发 R17 的拒绝，现在 R45 先处理了它，所以该夹具用 `enable_r45 = false` 的配置，保留原覆盖。
3. R44 的两个"拒绝"负例（`#00` 取址、`#02` 传给非查表函数）：候选条件（必须整体传给查表）引入之后，局部变量若从不传给查表就静默不动，所以两个夹具里各加了一次 `vqtbl4q_u8(v, …)` 调用，使变量成为候选，再触发原来的拒绝原因。

## R45 与 `r33_standin.py` 的对照

W09 的 stand-in 脚本对同一个 velu 单元做同样的上移。`logs/r45-vs-standin.diff`（standin 输出 vs 工具输出）只有三处差异：

1. 名字：stand-in 用 `qcp_table`，工具用 `qcp_<函数>_<NAME>`（`qcp_xnn_f32_velu_ukernel__avx2_rr1_lut4_p4_perm_u32_table`），引用处相应改名；
2. 存储类：stand-in 去掉了 `static`，工具保留 `static const`；
3. 多一条空行。

**对 W09 的影响：** W09 的 `check.py` 里 `table_init_lemma` 引用了 `qcp_table`，换用工具输出时要改成新名字（或者让 check.py 从 `lowering.json` 的 R45 事件读名字）。去掉 `static` 与否不影响 QCP：W09 的单元里表只被读，QCP 符号执行在两种形式下都通过，这里我用工具的 `static` 形式跑通（`logs/r45-qcp/qcp.log`）。

## 发现的问题与限制

**QCP 缺陷（新增，2.1.4）：**

- **`-0.f` 打印成 `(0.)`：** QCP 把没有数字的浮点字面量 `N.f` 打印成 `(N.)`（`-0.f` 变成 `(0.)`，同时丢了符号，`(0.)` 还是个 Coq 词法错误："Lexer: Undefined token"）。R43 绕开这个问题（补 `.0`）。复现：`scratch/r43qcp/`。这是 W15 check.py 里 sed 的来源。
- **函数内的 float/double 数组：** QCP 前端不能解析函数局部的 `static const float t[N] = {…}`（"Unsupported array initializer"）；R45 绕开。
- **`XNN_ALIGN(n)` / `__attribute__((aligned))` 声明前缀与初始化式的尾逗号：** QCP 前端也不接受，R45 在上移时去掉。
- **B1：** 本轮 W09 的 QCP 单元已用 `scan_goal.py` 扫描，398 VC、0 个重复地址，未触发。W25 和 W26 在本轮只做规则工具的 0 拒绝与宿主差分，没有产出 QCP goal 文件，不适用。

**限制：**

- **W26 的 X-C NEON 单元无法对真实 `arm_neon.h` 编译：** X-C 之后的调用是 `qcpo_*` 合同形式，宿主上用头文件重新生成的版本。所以 W26 的证据是"原版 C 函数体 vs R44 前后"的宿主差分（三方一致）加 `R44 header` 夹具（zig aarch64 + qemu-aarch64 对真实 intrinsic 比对重组的 tuple 调用），不是对 X-C 单元本身的 QEMU 差分。
- **R45 丢弃对齐：** `XNN_ALIGN(n)` 只影响对象的对齐，不影响 C 语义（读取不依赖对齐）；但 QCP 里不再记录这一前提。如果后续证明需要对齐前提（SIMD 对齐加载的合同），要在合同里另说。
- **R17/R45 的逃逸检查漏洞：** `static_escape_check` 只查表名出现的位置，表的地址若先存进全局再被别处使用不会被抓到；对 R45 来说，函数内 static 数组地址被写入全局属于极端情形，我保持与 R17 一致的保守度（沿用同一检查），在这里记录。
- **冗余检查互相遮蔽：** R46 的"每个嵌套调用必须纯"与"最外层不得不纯"、R45 的声明符个数检查与声明符前文本检查、R44 的非常量下标检查与纯文本检查，行为上互相冗余。变异把它们一起去掉才咬住，所以任何一个检查单独都没有对应的变异；这些检查保留作防御。
- **R44 里未被变异覆盖的防御性检查：** `.val` 的类型不对、原型参数文本检查，没有对应的变异（我没有构造出让它们单独生效的输入），保留作防御。
- **mut_0、mut_4 很慢：** 这两个变异要跑整个 R46 + R29 + R30 + X-C 组（117 个夹具），在负载下需要 40–60 分钟，其余变异几分钟内完成。

## 决策项（需要监督者裁定）

1. **R45 丢弃 `XNN_ALIGN(n)`**（见上）。请确认 W09 的 QCP 合同不依赖该对齐；若依赖，需要在合同里表达。
2. **R45 的命名 `qcp_<函数>_<NAME>` 且保留 `static`**，与 W09 的 stand-in 不同（见对照）。请确认 W09 的 `check.py` 改用工具输出，`table_init_lemma` 改名。
3. **R46 对所有 ISA 生效**（R29 在 x86 和 NEON 都开着），因此四个 v1.13 夹具的期望改变（见上）；R17 的正对照改用 `enable_r45 = false`。
4. **R44 的候选条件与对原型的改写：** 候选必须"整体传给一个主文件里有原型的查表 intrinsic"，callee 原型在主文件文本里被改写（tuple 形参换成 N 个分量形参）；不满足的 tuple 局部静默不动，不拒绝（否则 x32-packw 等真实 arm_neon.h 源文件会被拒绝，回归曾发现）。请确认"静默跳过"是可接受的：未处理的 tuple 局部在后面仍会被 X-C 拒绝或原样保留，没有悄悄改变语义。
5. **NEON 宿主头文件对拆开的查表调用重组 tuple**（`gen_xc_header`）：重组只在宿主头文件，不在被证程序里；被证程序里的 `qcpo_vqtbl4q_u8(&r, &v_0, &v_1, &v_2, &v_3, &idx)` 与合同库对应。
6. **R43 对所有 ISA 生效**，包括 RVV（RVV 单元里没有此类字面量，回归字节相同）。
7. **`make_nested` 里 `name == anc.name` 的静默例外：** 同名宏嵌套（`MAX(MAX(a,b),c)`）沿用 v1.13 的行为，不记原因；没有夹具能构造出它出错的情形，保留。

## 重试与返工

- R46、R45 第一版后，R29/R45/R17 的几处夹具失败做了修复；`coq.py`（宿主 Coq 检查）重写过一次；R44 变异 28 的夹具加强过一次（原夹具太弱，变异不咬）。
- 第一次完整变异运行出现异常（若干 NO-BITE），原因是期望夹具列表写错或冗余检查互相遮蔽：重新定义了变异 5、8 和下标 03（把冗余检查一并去掉），修正了期望列表（R46 counter、R46 never-located、R44 下标 03/04 拆成越界与非常量两个变异）。
- 规则回归（RVV/NEON）抓到 R44 候选条件的回归：x32-packw 被拒绝（没有候选条件时 R44 碰了从不传给查表的 tuple 局部）。加了 `passed_to_lookup` 和两个"不处理"夹具后修好，回归逐字节相同。
- R44 宿主头文件对拆开的查表调用最初没有重组 tuple，W26 单元编译失败；加了重组和 `R44 header` 夹具、变异。
- `regress/reg114.sh` 第一次没清旧输出，`regress/out-v114` 的陈旧 `lowering.json` 造成一个假的 "extra"，旧的 `logs/reg114.done` 也误导过；脚本开头加了 `rm -rf`，重跑。x86 比对在 x86 运行结束前被我提前执行过一次，重跑。
- 变异 mut_4 在 2400 s 的超时下被杀，harness 没有标记，记成了假 NO-BITE；harness 现在要求输出里有 "N/M cases as expected" 行，否则标 INCOMPLETE，超时放大到 5400/5600 s。之后又有一次完整运行 33 BITES + 1 INCOMPLETE（R46 never-located 在负载下被杀），本次最终运行 34/34。
- 变异运行曾因后台运行重叠而互相覆盖日志，之后改为一次一个，子集变异用 `scratch/mutsub.sh` 在独立目录里运行。
- 额度中断后重新核对了哈希并重跑最终的规则全集、回归、差分和变异，没有沿用中断前的结果（所有证据日志的时间都晚于最后一次修改工具的 22:00）。

## 清理

无残留 qcp/coqc/规则测试进程；`/tmp/vk-w05-tool-v15/claude-2069/` 下的调试目录（`r29legacy_*`、`r46cfg_*`、`r44hdr_*`、`r44exec_*` 等）已清理。

---

# 第 11 轮：rvv_ptr_lower v1.13（R31 括号目标、G1、R33/G5、R39、R40/R41、R34、R42）

## 结论

**完成（待监督者复检）。** v1.13 在我的 v1.12.1 上实现了 MSG-11 的第 1–5 项，第 6 项（HVX X-C）给出工作量估计并推迟到 v1.14。四个目标原版全部 0 拒绝（见"解锁的原版"）：W19 vexp FMA3、W13 vtanh FMA3、W26 transposec 4x4 SSE、W15 vcopysign 的 HVX 与 AVX 单元。规则夹具 341/341 如预期；变异 126/126 咬住；回归相对 v1.12.1 只有预期差异（RVV 35 + NEON 40 的输出 307 个文件逐字节相同）。

## 最终命令与结果

工作目录 `work/`；工具副本 `rvv_ptr_lower-v113/`，基线 `rvv_ptr_lower-v1121/`（未动）。

| 项 | 命令 | 结果 | 日志 |
|---|---|---|---|
| 规则夹具全集 | `bash regress/rtfull113.sh`（27 个前缀块并行，每块独立 `--out`） | **341/341 如预期**，各块 rc=0 | `logs/rtfull113-*.log`、`logs/rtfull113-summary.log` |
| 变异（126 个） | `bash regress/mutants113.sh`（旧 89 + 新 37，运行前断言每个 `old` 串恰好出现一次） | **126 BITES / 0 NO-BITE，0 TIMEOUT/OOM**，`exit=0` | `logs/mutants113.log` |
| RVV 35 + NEON 40 回归 | `bash regress/reg113.sh`（内含 `regress/go.sh`）；`python3 regress/compare113.py regress/out-v1121 regress/out-v113` | go.sh `exit=0`（71 个 OK，4 个 NEON 拒绝，与 v1.12.1 相同）；**identical_files=307 different=0 extra=0** | `logs/regress-v113.log`、`logs/out-v113-vs-1121.cmp` |
| x86 六组 | `x86/run_x86_113.sh`；`compare113.py x86/o1121 x86/o113` | 5 个 kernel rc=0、确定性、幂等；identical=88，1 个 DIFF-TEXT（`vabs-avx-pp-idem.log`，见下） | `logs/x86-run113.log`、`logs/x86-cmp113.log` |
| HVX 五组 | `bash hvx/regen113.sh` | 五组对 v1.12.1 全部 `different=0 extra=0`；`o17pp` 仍 rc=1（同样 5 条拒绝） | `logs/hvx-regen113.log` |
| 解锁的原版 | `bash scratch/unlocked113.sh`（v1.13 与 v1.12.1 并排） | 见下表 | `logs/unlocked113.log`、`unlocked/` |
| W19/W13 宿主差分 | `bash scratch/diff113.sh` | 原版 vs 规范化输出，`-O0/-O2/-O3`，每个 28000 例，**0 不一致**；篡改对照（`8388735.0f`→`8388736.0f`）28000 例全不一致 | `logs/diff113.log`、`logs/diff113-tamper.log` |
| W26 宿主差分 | `bash scratch/diff113w26.sh`；`... tamper` | `-O0/-O2/-O3` 各 7260 例（bw、bh 1..11，随机步长），**0 不一致**；篡改对照（`o1 = o0`→`o1 = o2`）1959 例不一致 | `logs/diff113w26.log`、`logs/diff113w26-tamper.log` |

**x86 唯一差异的解释：** `vabs-avx-pp-idem.log` 是 `vabs-avx-pp`（`f32-vabs-avx.exp.c`，已知的 RVV 式预处理输入）的幂等性检查日志，在 v1.12.1 和 v1.13 下都是同一个 `FileNotFoundError`（该输入两版都被拒绝，没有 normalized.c）。差异只是日志里工具路径和 traceback 行号。不属于行为变化。

**RVV x32transpose 的一次回归（已修）：** 第一版 R39 文本形式会碰到 `XNN_UNREACHABLE`（对象式头文件宏展开出的 `do { __builtin_unreachable(); } while (0)`），`Lowerer.span` 以 MACRO 拒绝整个 RVV `x32transpose`。修复：R39 文本形式只处理范围起止都落在主文件原文的 do-while(0)；宏里的对象式 do-while(0) 不动（宏形式只展开函数式宏）。新增夹具 `R39 negative: ... XNN_UNREACHABLE shape` 和变异（plain 范围守卫去掉）。修复后 RVV 35 个全部与 v1.12.1 逐字节相同。**这是夹具没覆盖、靠回归比对抓到的，说明回归比对不能省。**

## 解锁的原版（0 拒绝）

| 来源 | 命令（`scratch/run1.sh`） | v1.12.1 | v1.13 |
|---|---|---|---|
| W19 `f32-vexp-fma3-rational-3-2-div.c`，`--isa x86 --entry ..._u32` | 原文 | REJECTED 1 | **OK，0 拒绝**（rewrites=174） |
| W19 同一单元，`--preprocessed`（`v113/pp19/pre.c`） | | REJECTED 1 | **OK**（rewrites=5525） |
| W13 `f32-vtanh-fma3-rational-9-8-div.c`，`--entry ..._u16` | | REJECTED 1 | **OK**（rewrites=134） |
| W26 `x32-transposec-4x4-sse.c`，`--isa x86` | | REJECTED 1 | **OK**（rewrites=68） |
| W15 `f32-vcopysign-hvx.c`，`--isa hvx --entry ..._hvx_u32` | | REJECTED 1 | **OK，0 拒绝**（rewrites=19） |
| W15 同一文件，不带 `--entry`（全部入口） | | REJECTED 4 | **OK，0 拒绝**（rewrites=97） |
| W15 AVX vcopysign，真实预处理单元 `g5/vcs.i`，`--entry ..._avx_u16` | | REJECTED 1 | **OK**（rewrites=5391） |
| vabs AVX，真实预处理单元 `g5/vabs.i` | | REJECTED 1 | **OK**（rewrites=5361） |

G5 验收（真实 vabs `--preprocessed` 单元和 W15 AVX vcopysign 都是 0 拒绝）达成。两个单元由 `scratch/g5.sh` 用目标头文件真正预处理生成（`logs/g5.log`），不是手写。

## 修改清单

规则（编号说明见"决策项"第 1 条）：

- **G1：** R29 的 `body_kind` 遍历里，`__assert_fail` 调用不算不纯（不返回，不写程序可观察内存）。`assert` 条件本身出现不纯调用或写非局部左值时仍然拒绝（两个反例夹具）。依据：监督者队列 G1。
- **R31 括号目标：** 赋值目标 `(v) = f(..)` 按 `v = f(..)` 处理；`(v) += w` 之类仍拒绝。为 R42 拆开后的声明服务。
- **R39（队列里的"R38"）：** `do { S } while (0);` → `{ S }`。依据 C11 6.8.5.2（条件为 0，体恰好执行一次）。S 中有绑定到本循环的 `break`/`continue` 就拒绝（嵌套循环捕获 break 和 continue，`switch` 只捕获 break）。体不是块、`do` 与体之间或 `while (0)` 里有注释或异常拼写一律拒绝。两种形式：文本形式（主文件原文里的 do-while(0)）；宏形式（函数式宏 `SWAP` 之类，先用 `expand_local_macros` 展开，仅限体里 do-while(0) 是整个宏体的宏）。对象式宏里的 do-while(0) 不动。
- **R40：** 白名单里的头文件宏（x86 的 `XNN_SIMD_CONST_F32`、`XNN_SIMD_CONST_F32_FROM_INT32` 等；HVX 的同名宏及 `XNN_SIMD_CONST_F32_VARNAME` 辅助宏）在主文件里的调用展开成 `const T v = e;`（一个或两个声明）。展开体形状经正则检查，不符则不展开（fail closed）。白名单在 `config.json` 的 `isa.x86/hvx.r40_macros`，开关 `enable_r40`。
- **R41（预处理 x86）：** 对 `clang -E -dM` 得到的宏型 intrinsic（如 `_mm256_blend_ps` 展开成 `__builtin_ia32_blendps256`），表驱动地识别展开后的调用点，仅当 cast 层与宏体完全一致才折回成对 intrinsic 原型的调用，并补原型；有歧义的 builtin 不入表，站点保持原样，之后由 R31 拒绝。最多 8 趟。开关 `isa.x86.enable_r41`。
- **R34（所有 ISA）：** `*(uint32_t*)&x`（x 是用字面量初始化的局部 `const float`，且该取址是 x 唯一的取址）→ binary32 位型字面量 `(uint32_t)0x…u`。只折叠恰好是 binary32 值的字面量（`0.1f` 不折叠，`16777217.0f` 不折叠）。负字面量按取负后的值折叠。
- **R42（随 `enable_xc`）：** 全部为向量类型的多声明符声明 `V a = e1, b = e2;` 拆成两条（保持顺序；含 `const` 前缀）。含标量或指针的混合声明不拆（仍由 R31 拒绝）。依据：与拆开写语义相同（C 的声明符求值按序，且初始化表达式之间有顺序点）。

**R34 的符号 bug（本轮发现并修复）：** 第一版把 `-0.5f` 的精确性检查按取负前的值，取负后写成了正的位型。固定夹具用 `-0.0f`、`-0.5f` 的宿主差分抓到，修复为 `(-value if neg else value)` 与 `neg ^= opcode == "-"`；变异 `R34 the sign of a literal is applied` 覆盖。

配置与文件 sha256：

- `rvv_ptr_lower-v113/rvv_ptr_lower.py` `6c61715975bced94361bf7c375935caf504f805d2682a8d4234abde521f68d13`（版本串 `rvv_ptr_lower 1.13.0`）
- `config.json` `40a202515254dfa3c7439bc19c68a32b014e312f946d9f1ef835d5295608ab69`；`config-neon-xc.json` `df022550459d936238843b8c981519476e0b7921cd89a7f2abfcff6cf224fab7`
- `README.zh-CN.md` `263afad56c870898d1371f7ffcaed0196e8fe7575d8f48342ca64cb223f22db9`
- `rule_tests.py` `68112eba9f48223bdb0f675b663419a55411deb7d8eb1aa2a514ca6de46f2b10`；`rule_tests_v113.py`（新）`7bd0e416a02d8fa812efebf3a117f5539da225cb09b8353b464ff68ab25f55b0`；`rule_tests_v112.py` `453c5e7c1f28825fec1c14059457b4308e83947df8d56e0d5cf434c4c6dc7de3`；`rule_tests_v110.py` `ce0fcc7bada3e368f02eac3034d8106121d03be5b2494fec3cfb38aa33b37a30`
- `regress/mutants113.py` `0e79505aed1f50a2a735c11a6aa360aa67a5bef11c94dec1e952d409795b738b`；`mutants113_new.py`（新，37 个）`0122f300fa2413e24dd0d3aa0b201a04719f73d50f97628f80adaa427d2a4cea`；`mutants1121_xc.py` `db767b243834f7c76641605be220d09d591c804edbedb8d8c0ba0fd294f2b8f8`

**每条规则的夹具和变异：** 新夹具共 40 个（G1 4、R39 14、R40 4（含 R40+R34 的 HVX 例）、R34 11、R41 3、R42 3、R31 括号目标反例 1，见 `rule_tests_v113.py`；每条规则都有正例、反例（拒绝或原样保留）和负控）。37 个新变异：G1 3、R39 12、R40 5、R34 7、R41 5、R42 4、R31 括号 1 —— 每个都用预先指定的夹具前缀要求"这些夹具必须失败"，不用空列表。

**预期的夹具变化（相对 v1.12.1，各一处）：**

1. `X-C rejected 19: two declarators with a vector`（`rule_tests_v110.py`）：R42 现在会拆全向量声明，原样例被接受。改成向量 + 指针混合声明 `__m256 q = ..., *s = &q;`，仍由 R31 拒绝。
2. `pure_extra negative control (neon)`（`rule_tests_v112.py`）：原夹具靠 `__assert_fail` 不纯来演示 `pure_extra` 的作用；G1 让它纯了，所以 NEON 的 `pure_extra: ["__assert_fail"]` 现在多余（保留无害）。改用一个非 assert 的声明未定义函数 `probe_ok`：`pure_extra` 里列了才纯（`NX_PEX_CFG`），列表为空时 R29 拒绝（`NX_NOPE_CFG`）。
3. 变异 `pure_extra ignored`（`mutants1121_xc.py`）：X-C 夹具 XP 不再依赖 `pure_extra`（G1），预期失败夹具由 `[XP, pure_extra positive]` 改为 `[pure_extra positive]`。第一次完整变异运行里这个变异报 NO-BITE（期望 2，咬住 1），确认是此原因后改预期并重跑；改后 126/126。

## 发现的问题与限制

- **QCP 缺陷 B1：** 本轮没有产出新的 QCP VC，不适用 `scan_goal.py`。NEON 一侧仍应按监督者说明用 `config-neon-xc.json`，ledger 记录其 sha256（上表）。
- 解锁只说明规则工具对原版 0 拒绝，**不代表这些包的证明已通过**：W15 的 shim 单元仍有 do-while(0) 形式的 assert 和 `qcp_mm256_maskload_ps` 缺口，不在本轮范围（见 W15 自己的报告）。
- R42 的存储类检查（`static` 向量多声明符）不可达：R17 先拒绝，所以没有对应夹具；保留作防御。
- R39 的"体必须是块"和"拼写必须朴素"两层检查在行为上互相冗余，单独关掉任一层都不会让夹具失败，故变异把两层一起关掉才咬住。

## 决策项（需要监督者裁定）

1. **编号冲突：** 队列里的"R38"（`do { S } while (0)` → `{ S }`）与我的 R38（X-C 末尾删除死的按值原型，v1.12 起）重名。我把前者命名为 **R39**，日志里 `rule` 字段是 `R39`。如果监督者希望对齐队列编号，需要把我的旧 R38 改名，涉及夹具和变异的名字，我建议保持现状，在队列文档里加注。
2. **R42 是新增规则**（队列未列，是为了让 W19/W13 的 `__m256 a = ..., b = ...;` 声明通过 X-C）。如不接受，W19 和 W13 会在 R31 回到拒绝。请审核。它与 R31 括号目标扩展是配套的。
3. **R41 表驱动：** 表来自目标头文件的 `clang -E -dM`，不是手写。有歧义的 builtin 不入表。请确认可以接受这种"从头文件机械推出"的方式。
4. **HVX `r40_macros` 含 `XNN_SIMD_CONST_F32_VARNAME` 辅助宏**，因为 HVX 的 `XNN_SIMD_CONST_F32` 展开里嵌套了它。
5. **R39 对非块体和带注释的体一律拒绝**，而不是尽量处理（fail closed）。
6. **R34 只折叠恰为 binary32 的字面量。** `0.1f` 这类不折叠，保持原样，之后由后续规则或 QCP 决定。W15 HVX 目标用到的 `-0.0f`、`0.5f`、`-0.5f` 等都精确，能折叠。
7. **x86 `xc_ptrform` 实验已放弃：** 中途试过给 x86 加指针形式豁免，无收益，已删，不在 v1.13 里。

## HVX X-C 工作量估计（第 6 项，推迟到 v1.14）

HVX 目前走 `Lowerer` 路径（`qcp_p_*` 指针操作，`xnn_*` 头文件 wrapper 已是指针形式）。W15 的 HVX 单元用 v1.13 已是 0 拒绝，所以 X-C 对 W15 不是阻塞。需要 HVX X-C 的情形是：单元内有按值 `HVX_Vector` 形参或返回值的辅助函数（例如 qs8-qc8w-gemm 的 `rescale_fp32`，现在由 `VECPARAM` 拒绝）。工作量：把 `Lowerer` 的 ops 记录和 X-C（R31/R32/R24/R38/`xc_postcheck`）合并，约 1.5–2 天，主要在 (a) ops 记录统一，(b) HVX 的 `HVX_VectorPair`/`HVX_UVector` 类型与指针形式的出参，(c) 每条规则的夹具和变异（估计 40+ 夹具、25+ 变异）。风险中等。推荐推迟，等有一个真正需要的 kernel（qs8-qc8w-gemm）再做。

## 重试与返工

- 规则夹具并行分块时共用 `--out` 目录互相覆盖，改成每块独立目录后重跑（无结论影响）。
- 变异运行被重叠的后台运行污染过一次，改为单独运行、不重叠。
- 新变异第一轮有 4 个不咬，原因是夹具没覆盖对应路径；做法是替换或补夹具（含 R39 的 break/continue 屏障、R42 的依赖初始化），没有放宽预期。
- 完整变异第 1 次：`R39 text form disabled` 的替换串在 R39 回归修复后失效，运行前的唯一性断言抓到（0 个变异被运行），改了替换串后重跑；第 2 次完整运行 `pure_extra ignored` NO-BITE（见上，改预期），第 3 次 126/126。
- 额度中断（11-09）：中断时的完整变异运行已完成，重新核对哈希、重跑最终的完整变异和差分，没有沿用中断前的结果。
- `unlocked113.sh` 和 `reg113.sh` 在 R39 修复后整体重跑。

## 清理

无残留 qcp/coqc/规则测试进程；`/tmp/vk-w05-tool-v15/claude-*/rvv_ptr_lower_*` 调试目录已清理。

---

---

# 第 10 轮：rvv_ptr_lower v1.12.1（G-R24w + R35 + R36）

## 结论

**完成。** v1.12.1 在 v1.12 上加了三条规则，所有验收项达成：W21 的 AVX 原版 `f32-rmax-avx-u32-acc4.c` 用 `--isa x86` 得到 0 拒绝（v1.12 对它拒绝 1 条）；W14 的 RVV、NEON 原版都是 0 拒绝，生成形态与 W14 的手工补丁一致（RVV 只差一个内层 `}` 的缩进，记号序列相同；NEON 逐字节相同）；规则夹具 301/301，变异 89/89 咬住，RVV 35 + NEON 40、x86 六组、HVX 五组与 v1.12 比较，只有预期的变化（逐项解释见下）。没有修改仓库里的任何文件，也没有改任何 kernel 源码。

- 版本串 `rvv_ptr_lower 1.12.1`；基线 `work/rvv_ptr_lower-v112/`（未动，`rvv_ptr_lower.py` sha256 `cea46c1c…145a`）；工作副本 `work/rvv_ptr_lower-v1121/`。
- `config.json`、`config-neon-xc.json` 与 v1.12 逐字节相同（`cmp` 确认）。

## 最终命令与结果

| 项 | 命令 | 结果 | 日志 |
|---|---|---|---|
| 规则夹具全集 | `bash regress/rtfull1121.sh`（21 个前缀并行，含新增 G-R24w、R35、R36） | **301/301 如预期**（285 + 16 个新夹具），21 块 rc 全为 0，0 个 FAIL | `logs/rtfull1121-*.log`、`logs/rtfull1121-summary.log` |
| 变异（89 个） | `bash regress/mutants1121.sh`（基线 v1.12.1） | **89 BITES / 0 NO-BITE，0 个 TIMEOUT/OOM**；63 个旧变异里 1 个被取代，新增 27 个 | `logs/mutants1121.log`、`regress/mutants1121/mutants.json` |
| 变异替换串唯一性 | `python3 regress/mutcheck1121.py` | 89 检查，0 错 | 终端（运行时输出 `checked 89 mutants; bad: 0`） |
| RVV 35 + NEON 40 回归 | `bash regress/reg1121.sh`（内含 `regress/go.sh`）；`python3 regress/compare1121.py regress/out-v112 regress/out-v1121` | go.sh `exit=0`（71 个 OK，4 个 NEON 拒绝，与 v1.12 相同的 4 个）；对 v1.12：`identical_files=301 different=5 extra=1`，5 个不同文件和 1 个多出文件**全部来自 2 个 kernel**，逐项解释见下 | `logs/regress-v1121.log`、`logs/out-v1121-vs-112.cmp` |
| x86 六组 | `bash regress/final1121.sh`（`x86/run_x86_1121.sh rvv_ptr_lower-v1121 x86/o1121`；`compare1121.py x86/o112 x86/o1121`） | 5 个 kernel rc=0、确定性、幂等；`identical_files=88 different=1 extra=0`；那一处是 `vabs-avx-pp-idem.log`（预期拒绝的 `--preprocessed` 用例，v1.12 同样 rc=1，日志里只有 traceback 的路径和行号不同） | `logs/x86-run1121.log`、`logs/x86-cmp1121.log` |
| HVX 五组 | `bash hvx/regen1121.sh` | 五组对 `hvx/final112` 全部 `different=0 extra=0`；`o17pp` 仍 rc=1（与 v1.12 相同的 5 条拒绝） | `logs/hvx-regen1121.log` |
| W21 AVX 原版（G-R24w 验收） | `scratch/run1.sh rvv_ptr_lower-v1121 <W21>/impl/f32-rmax-avx-u32-acc4.c g1121/w21-new --isa x86`；对照 `g1121/w21-base112` | v1.12：`REJECTED rejections=1`；v1.12.1：`OK rewrites=25`，0 拒绝；`load_tail_reduce_minmax_f32` 的 `vmax` 记为 `const-ptr-copy-in` | `g1121/w21-new.log`、`g1121/w21-base112.log` |
| W21 AVX 宿主差分 | `bash scratch/w21diff/run.sh`（gcc `-O2 -mavx2 -mfma -ffp-contract=off`，原版 vs 工具输出加 `qcp_x86_ptr_ops.h`；batch 1..137 个 float，每个 400 组随机数据，含 NaN（含 payload）、±0、±inf、非规格化数） | **54800 例输出逐字节相同**（两侧哈希同为 `20fa307f7ae4a92d`） | `scratch/w21diff/*.out`、`*.err` |
| W14 RVV 原版 | `scratch/w14cmp.sh rvv_ptr_lower-v1121 new`；`bash scratch/w14diff.sh` | 0 拒绝；生成形态与 W14 补丁一致，见下 | `g1121/w14-new/`、`g1121/w14-patched.c` |
| W14 NEON 原版 | 同上 | 0 拒绝；`normalized.c` 与 W14 `proof/lowered/neon/` **逐字节相同**（版本串除外） | 同上 |
| W14 RVV QEMU 差分 | `bash scratch/diffw14.sh`（`scratch/diff_w14_new.py`：W14 的 908 个用例，VLEN 128/256/512 × `rvv_ta_all_1s` false/true，共 6 种配置；原版 vs 工具输出的 `normalized.c` 与 `lowered.c`） | **三者输出逐字节相同，`all_equal: true`**（每种配置 908 个输出） | `logs/diff_w14_new.json`、`logs/diff_w14_new.log` |

## 修改清单（只在 `work/` 内）

sha256：

- `rvv_ptr_lower-v1121/rvv_ptr_lower.py` `930b533a166fa5d4469d6fbc7ff7f59f573a29d0db1788130e9a552420719d08`
- `config.json` `267352191be4140b0c2e606b19a490313b30975dfe247b0f7ef38db5e41020db`（同 v1.12）；`config-neon-xc.json` `5b066e6ffacca38476169ecc62507002567e10466888af674ea0c98497a7d14b`（同 v1.12）
- `README.zh-CN.md` `80c0b75315f4547a2a4126e986099a671942e4e6540ae8c202ddb14ad328bc04`
- `rule_tests.py` `3264cf5a138a998693898d8e6fb446398aac28fa99e5b9c2c8716546be4415df`；`rule_tests_v110.py` `8daf513caf2a254112750a39e0811008640bf9209a69500befaf3bf35d36e5fe`；`rule_tests_v1121.py`（新）`e4e6ca3f1086c6df4e210f34626c4c63d935d1988dc95325c3c70ada67367f60`
- `regress/mutants1121.py` `64664de603f177b1e32d1328714abccc9653883599b993f1204085a7e3ef76f6`；`mutants1121_new.py`（新）`6de6bdca8a2464cb37dc9729b43f64b8e1c078d15124f0d433cdd50cd34837c7`；`mutants1121_xc.py`（`mutants112_xc.py` 的副本）`8940db78409d43b5d93b7aeb737eb1dea6ce4cab235c93537fa8205f23bafc58`；`mutants1121.sh` `e3e4b0983b6827105545988844fdf070176525de40f10edc52d5894d3f0ab9c5`；`mutcheck1121.py` `247228fd3f997e67a949a0b9b334de3669ce206131719f3333bad18f2e2bf2c7`
- `regress/rtfull1121.sh` `538a1d5be677477ac959bc37ee1bc0c565f7392c4356c33216e9502157e881b7`；`final1121.sh` `36c7c38e09cea61168d21d398d692f130d836067d0850e2635a38b2b78b1e093`；`compare1121.py` `eabb0818004b58fbcf475e550bffbcaf5221208547fef03a60eb85226a4c27c2`；`reg1121.sh` `5f9873195971cbeee4c407d69ef2eb93494c8d652bf3660c2ba0ad53cf31c706`；`reg1121b.sh` `1ece583665f16adf870b9b52c5f67c427cedd232f69ca99b48ed78c0f2681d03`
- `hvx/regen1121.sh` `acd6aa9f6fdca741ed0f4778025c38c6d9de3b30634f27352925fd286b7451ab`；`x86/run_x86_1121.sh` `7fd8653854a49beece9995a1f94fe6fd167297b369b40e1c2ebfde7bd2d7d329`
- 差分脚手架（非交付物）：`scratch/diff_w14_new.py` `452c03ccd36ca9e01f108306406d14d1d1168b43e9d8cd061200e64efbe7bebe`；`scratch/w21diff/h.c` `ec3c3cab271ebc5ff8599ee257a761a75686660c55551c0d124018308ef36462`；`scratch/w21diff/run.sh` `39bf9947e2770ca38f9b88960d5ae6b407875ae5f77a4dc7fa70a19b941b69b2`

规则变化：

1. **G-R24w**（所有 X-C ISA，x86、NEON X-C 配置）。单元内 `static` 函数的按值向量形参，函数体对它赋值或取地址时不再被拒绝：形参改成 `const T *qcpp_x`，函数体开头插入局部拷贝。**字面写法 `T x = *qcpp_x;` 被实现为 `T x; qcp_copy_T(&x, qcpp_x);`**（按值向量的初始化 `T x = <变量>` 正是 R32 要消除的形式，出参拷贝与它同义）。拷贝之后函数体里的 `x` 保持原样，不再改成 `(*qcpp_x)`；没被写的形参照旧。`lowering.json` 里被拷贝的形参 role 记为 `const-ptr-copy-in`。实现是 `copy_in_params`（预遍历，沿用 `ref_write`，对 `xc_ptrform` 豁免的指针形式调用不算写）加 `run()` 里每个函数在 `{` 后插入一条零长度 R24 编辑。`finish_params` 里原有的"形参被写"拒绝保留，作为第二道检查（正常情况下不再可达，没有对应变异体，已在 README 说明）。仍拒绝：写入方式本身不被 X-C 支持（`v += w`，R31）、非 static、调用处向量实参不是变量等。
2. **R35**（所有 ISA）。`for (I; C; a, b) {S}` → `for (I; C; ) { {S} a; b; }`；逗号树展平，任意个表达式，顺序保持；S 外面再套一层块。拒绝：体里有作用于本循环的 `continue`（内层循环自己的 `continue` 不算；`switch` 里的 `continue` 算）、体不是块、增量在宏里（MACRO）。
3. **R36**（所有 ISA）。`while (e)`、`for (; e; )`、`do … while (e)` 里裸的整型/指针条件 → `e != 0`（不是主表达式/后缀表达式时写成 `(e) != 0`）。比较、`&&`、`||`、`!`、整数字面量、空条件不改。R15 改写出的 `while (v)` 同样写成 `v != 0`。条件在宏里 → MACRO 拒绝。
4. 夹具 285 → 301（+16）：G-R24w 正例两个（x86、NEON 含宿主 gcc 差分）、拒绝两个；R35+R36 标量正例四个（x86/rvv/neon/hvx 配置，含宿主 gcc 差分）、R35 拒绝五个（continue 直接/switch 内/嵌套块内、非块体、宏）、R36 拒绝一个（宏）、负控两个（嵌套循环自己的 `continue` 不阻止外层；单表达式增量不动）。`rule_tests_v110.py` 的 XR 27 改成"GCC 向量运算符 `v += w` 被 R31 拒绝"（原来的"被写形参拒绝"已不再是行为）；原变异体"形参从不被写"被取代，新增 27 个，见 `regress/mutants1121_new.py`。

### R36 对指针的决定（QCP 实测）

QCP 2.1.4 上实测（`qcp1121/c1.c`、`c2.c`、`c3.c`，输出 `o1`、`o2`、`o3`）：`for (; n; )`（`size_t`、`long` 等宽整型）与 `for (; p; )`（指针）都被翻译成 `signed_last_nbits (x) (32) <> 0`，即按 32 位截断；`while (n)`、`if (n)`、`&&`、`!`、`!= 0`，`int`/`unsigned`/`unsigned char` 的 `for`，以及 `for/while (p != 0)` 的指针形式都没有这个问题。**决定：**整型和指针一律改写为 `!= 0`，不区分循环种类（`while`、`do-while` 并非 QCP 所必需，纯属形态统一，语义不变）。如果监督者希望只改写 `for`，改动是 `visit` 里去掉 `While`/`Do` 的两处 `r36` 调用；见决策项 1。

## 与 v1.12 的回归差异（逐项解释）

RVV 35 + NEON 40 共 306 个文件里，301 个与 v1.12 逐字节相同（版本串除外），5 个不同、1 个多出，全部来自两个 kernel：

1. `neon/x32-packw-gemm-goi`（`normalized.c` 1 处 2 行、`normalization.json`）：R15 把 `do … while (--k)` 改成 `k -= 1` 加条件；该条件原来写成 `while (k)`，现在由 R36 的 R15 分支写成 `while (k != 0)`（`} while (k);` → `} while (k != 0);`）。`rewrites` 里被改的是那一条 R15 记录，`output_sha256` 随之变。预期变化。
2. `rvv/f32-gemm-minmax`（`lowered.c` 48 行、`lowering.json`、`stdout.txt`、多出 `normalized.c`）：源码里 `while (__builtin_expect(nc >= 16, 1))`、`do … while (__builtin_expect(nc > 0, 0))` 等 24 处循环条件的类型是 `long`（`__builtin_expect` 的返回类型），是裸整型条件，R36 写成 `__builtin_expect(…, 1) != 0`；`rewrites` 355 → 379，增加的 24 条全是 R36，其余规则计数不变。v1.12 里这个 kernel 没有 normalize 编辑，所以没有输出 `normalized.c`；现在有 R36 编辑，所以多出这个文件。语义不变（条件就是与 0 比较）。**这是 R36 的副作用，不是 QCP 需要的**（这些是 `while`，QCP 对 `while (long)` 正确）；见决策项 2。

其余 73 个 kernel 与 v1.12 逐字节相同。x86 六组除上述预期拒绝用例的日志路径外逐字节相同；HVX 五组逐字节相同。

## W14 `proof/pending/` 对照

对象：`w14-e3-f32rmax/work/proof/pending/{r35r36.patch, r35r36.md, diff_r35r36.py}`，与 W14 原版 `impl/f32-rmax-rvv-u8v.c`、`f32-rmax-neon-u16-acc4.c`。

- **RVV**：新工具对原版的输出，与"W14 的未打补丁 lowered 文件 + `r35r36.patch`"相比，只有一处差别：内层 `}`（包住循环体的那一层）的缩进是 2 空格（工具）对 4 空格（W14 手工补丁）。记号序列相同，空白不影响语义。其余文件：`qcp_rvv_ptr_ops.h`、`qcp_rvv_ptr_ops.proto.h` 逐字节相同；`lowering.json` 不同（多了 R35/R36 的记录和不同的哈希，预期）。作为对照，v1.12 的输出与 W14 的未打补丁文件逐字节相同，说明 W14 当时用的就是 v1.12。
- **NEON**：`normalized.c`、`normalization.json` 与 W14 `proof/lowered/neon/` 逐字节相同（版本串除外）。用 `config-neon-xc.json` 对 W14 的 NEON 原版跑 X-C，v1.12 和 v1.12.1 都拒绝，与本轮的三条规则无关（拒绝信息是 `assignment text '' is not `__ret =``，来自 X-C 对真实 `arm_neon.h` 宏 intrinsic 的处理，v1.12 就是这样），不是回归。
- **QEMU 差分**：见上表，W14 的 908 个用例 × 6 种配置，原版 / `normalized.c` / `lowered.c` 三者输出逐字节相同。

## 发现的问题与下一步

- QCP 的 `for (; e; )` 32 位截断缺陷（`size_t` 与指针）：W14 已报告；本轮只补了 R36 的规避，复现在 `qcp1121/`。QCP 本身没有修。
- 宏拒绝的变异覆盖：R36 有（`R36 a condition inside a macro expansion …`，用原始范围绕过 `Lowerer.span`）；R35 的宏拒绝夹具（增量在宏里）有，但没有单独的"绕过 span"变异体，这一点没做。
- `_loop_continue`（R35 用）与既有的 `_continue_binds`（R15 用）逻辑几乎重复，只差"体本身是不是 `continue`"；留着没合并，避免本轮再改动 R15 的行为。
- 超出本轮范围（v1.13）：G1、G5、R34（G3）、HVX X-C，没有动。

## 需要监督者裁定

1. **R36 是否只改写 `for`**：QCP 只在 `for` 里出错，我对 `while`、`do-while` 也改写，是为了输出形态统一和任务要求的"所有循环"；W14 的手工补丁只改了那一个 `for`。代价见 2。
2. **`__builtin_expect(c, k)` 条件**：R36 把它写成 `__builtin_expect(c, k) != 0`（RVV gemm 类 kernel，24 处）。语义不变；如果希望对 `__builtin_expect` 调用豁免（保持原文），只需在 `r36` 里加一个 CallExpr 名字判断。要不要豁免？
3. G-R24w 的字面形式 `T x = *qcpp_x;` 被实现为 `T x; qcp_copy_T(&x, qcpp_x);`（理由见规则变化 1），请确认。

## 重试与中断

- 第一次启动的 v1.12.1 回归链（`regress/reg1121.sh`）没有跑完（疑似被后台回收）：RVV/NEON 35+40 和 HVX 已完成，x86 六组停在第一个 kernel 之后，没有写 `logs/reg1121.done`。我用 `reg1121b.sh` 补跑了 x86 和两处比较；之后又因为担心两条链同时写 `x86/o1121`，用 `final1121.sh` 在没有其他任务的情况下**干净重跑了规则全集和 x86 六组**，上表的 301/301 和 x86 结果来自这次重跑。RVV/NEON、HVX 的结果来自第一条链（它们只由那一条链写，没有并发写入）。
- 起初我对变异体 `mutants1121_new.py` 的替换串有几处写错（heredoc 把 `!` 改成 `\!`，以及缩进、重复出现的串），`mutcheck1121.py` 报出 9 + 3 个 BAD，修正后 89 个全部唯一匹配，再正式运行。
- 没有 coqc/qcp 进程；本轮所有规则测试、变异、差分都包在 `prlimit --as` 与 `timeout` 里，结束后检查没有残留进程。

---
# 第 9 轮：rvv_ptr_lower v1.12（NEON 启用 X-C；HVX 核查）

## 结论

**NEON X-C：工具与回归全部完成；验收里的 W13 vtanh NEON 单元 QCP 符号执行没有拿到 rc=0（两次都在 7200 s 上限被 timeout，rc=124），需要监督者裁定。** 其余验收项达成：B1 前后 VC 对比、W15 vcopysign QCP rc=0（123 s）、两个单元 0 拒绝、全部回归。HVX：不做 X-C，障碍已写明（见下）。G-R24w（队列第 9 项）**没有实现**（本轮任务文本未列入范围）。

- 版本串 `rvv_ptr_lower 1.12.0`，基线 v1.11 = `work/rvv_ptr_lower-v111/`，工作副本 `work/rvv_ptr_lower-v112/`。仓库里的工具未动。
- vtanh 详情：两次运行（run2 起于 19:41，run3 起于 20:14，机器负载约 800）里，QCP 都打出了 `End of function xnn_f32_vtanh_ukernel__neon_rational_9_8_div_u16`（符号执行本身分别约 83 min / 71 min 结束），但随后输出 Coq 文件阶段（`gen/*.sacgen.tmp` 停在 114688 / 8192 字节）直到 7200 s 都没有完成，进程被 timeout 杀掉，rc=124。对照：W13 在 v1.10 的原单元（未经 X-C）整核 QCP 为 2629 s，rc=0。X-C 版有 228 处重写、状态里的原子更多，再加上负载，是否本质上超过 7200 s 我无法区分。**没有超出限额重跑。** 建议：由监督者决定是否批准一次 14400 s、低负载时段的重跑；或者让 W13 在真实合同库、不带 `where` 的注解下直接跑（我的脚手架合同只是占位）。

## 最终命令与结果

| 项 | 命令 | 结果 | 日志 |
|---|---|---|---|
| 规则夹具全集 | `bash regress/rtfull112.sh`（18 个前缀并行） | **285/285 如预期**，各块 rc=0；中途后台任务被回收，R23/R27/R29/X-C 四块重跑，结果相同 | `logs/rtfull112-*.log`、`logs/rtfull112-summary.log` |
| 变异（63 个） | `bash regress/mutants112.sh`（基线 v1.12） | **63 BITES / 0 NO-BITE，0 个 TIMEOUT/OOM**；其中 11 个是本轮新增（X-C neon、R38 三个、指针形式豁免五个、typedef 脱糖、pure_extra 两个，部分合并计数见日志） | `logs/mutants112.log`、`regress/mutants112/mutants.json` |
| 变异替换串唯一性 | `regress/mutcheck112.py` | 63 检查，0 错 | 本轮中途运行 |
| RVV 35 + NEON 40 回归 | `bash regress/go.sh rvv_ptr_lower-v112 regress/out-v112 logs/regress-v112.log`；`python3 regress/compare112.py regress/out-v111e regress/out-v112` | exit=0；**306 个文件逐字节相同（版本串除外），0 不同，0 多出**。NEON 默认配置下 X-C 关闭，`^qcp_vst` 对 40 个 kernel 的输出没有影响 | `logs/regress-v112.log`、`logs/out-v112-vs-111.cmp` |
| x86 六组 | `bash x86/run_x86_112.sh rvv_ptr_lower-v112 x86/o112`；`python3 regress/compare112.py x86/o111 x86/o112` | 5 个 kernel rc=0、确定性、幂等；对 v1.11 `identical_files=88 different=1 extra=0`，那一处是预期拒绝的 `vabs-avx-pp`（与 v1.11 同样 rc=1）的幂等日志里的路径串（o111/o112） | `logs/x86-run112.log`、`logs/x86-cmp112.log` |
| HVX 五组 | `bash hvx/regen112.sh`（`hvx/final112` 对 `hvx/final111`） | 全部逐字节相同；`o17pp` 仍 rc=1（与 v1.11 相同的 5 条拒绝） | `logs/hvx-regen112.log` |
| NEON X-C，W15 vcopysign 单元 | 工具 `--isa neon --preprocessed --config config-neon-xc.json`；QCP：`env-exec.sh bash qcp-check/vcopysign/run.sh …` | 0 拒绝，146 处重写；**QCP rc=0，123 s** | `logs/qcp-vcopysign-xc.log`、`qcp-check/vcopysign/` |
| NEON X-C，W13 vtanh 单元 | 同上，`qcp-check/vtanh/run.sh` | 0 拒绝，228 处重写；**QCP rc=124（7200 s）× 2** | `logs/qcp-vtanh-xc.log`、`qcp-check/vtanh/run{2,3}.qcp.log` |
| B1 前后 VC | `repro/` | 见下 | `repro/evidence-vc.txt` |

## B1 前后对比（W13 `repro.c`）

`repro/evidence-vc.txt`：重写前（`before`）`caller_safety_wit_1` 左端同时有 `output_pre |-> x0` 和 `output_pre |->_`（自相矛盾，后续 VC 可空真）；工具（v1.12，指针形式）重写之后（`after`）左端只有 `output_pre |-> x0`，没有重复的存储单元。

## 修改清单（只在 `work/` 内）

sha256：

- `rvv_ptr_lower-v112/rvv_ptr_lower.py` `cea46c1cb57b2337ba6970fcc7629d7dbe3f4be079eb04702c1104b7f465145a`
- `config.json` `267352191be4140b0c2e606b19a490313b30975dfe247b0f7ef38db5e41020db`
- `config-neon-xc.json`（新） `5b066e6ffacca38476169ecc62507002567e10466888af674ea0c98497a7d14b`
- `README.zh-CN.md` `28cf066622f7b38b0a43b47d6972bff75517a80981e044a0e1d4f051df7b53c0`
- `rule_tests.py` `3ccaa07847941ef61f0ef7c8576397cfd55dfb6a63e6e6c39cf9c433011968a2`；`rule_tests_v110.py` `b13ed2b88ff5d5f86219b4b64a8160153f9c690f7373c3ec353b0dba452478ac`；`rule_tests_v112.py`（新） `0fa22c8af7dd8715caaa1c6fafb51e4b691fe421cf6130d66439205995fc6000`
- `regress/mutants112.py` `0fcf7cb97d7b6ae55f14f38300d2a8163f9daa8728dce294ff24bda2dbe78105`；`mutants112_xc.py` `8940db78409d43b5d93b7aeb737eb1dea6ce4cab235c93537fa8205f23bafc58`；`rtfull112.sh` `da1d3fddfc9cf6285678741e1e9f44ccb34bf8114da7ccbffaae65345002a6a1`
- 脚手架（非交付物）`qcp-check/vcopysign/gen.py` `b84ed9c3478fba806a747555423b64f2c754704979bead79f67e3ef0e7c15f67`；`qcp-check/vtanh/gen.py` `6fc4fbb701be158e648212cadbf849a405ac095374f9a4b146316af35abc0bc9`

规则变化：

1. **NEON 可启用 X-C**（`XC_ISAS = ("x86","neon")`）。默认关；用 `--config config-neon-xc.json`（`enable_xc` + `enable_r21`，后者必需）。需要 `--preprocessed` 的 shim 单元；真实 `arm_neon.h` 的宏 intrinsic 在非预处理模式下 R31 拒绝（`assignment text '' is not __ret =`），不是本轮缺陷。生成头 `qcp_neon_ptr_ops.h` / `.proto.h`。
2. **向量类型**：`is_vec` 本来就同时匹配拼写类型和脱糖类型，`xnn_simd_f32_t` 等 typedef 无需新正则（夹具和 `neon typedef desugaring` 变异确认）。
3. **`heap_write_regex` 加 `^qcp_vst`**：qcp_ 前缀的 shim store 视为堆写（预处理 shim 单元的 R22 会因此看到写；40 个 NEON 回归输出不变）。
4. **指针形式豁免 `xc_ptrform`**：只声明不定义、名称匹配 `heap_write_regex`、形参是 `const V *` 的函数，其 `&var` 实参既不算逃逸地址也不算按值使用。
5. **R38**：删除没被引用的、只声明的按值向量原型（名称匹配 `pure_regex` 或 `heap_write_regex`）及其 `/*@ */` 合同注释；这些原型在 QCP 里就是 B1 的来源。
6. **`pure_extra`**（NEON：`["__assert_fail"]`）：只声明的被调函数视为纯函数。仅 neon；x86 的同类需求（G1）留给 v1.13，W15 的 AVX 单元会遇到同样的 `assert` 限制。
7. 夹具 271 → 285（+14）。

## HVX 核查

HVX 走 `Lowerer` 路径（`qcp_p_*` 指针操作），`xnn_*` 头 wrapper 本来就是指针形式，B1 对只用头 wrapper 的 kernel 不出现。单元内按值向量的辅助函数（例如约 30 个 qs8-qc8w-gemm hvx kernel 里的 `rescale_fp32`）被 VECPARAM 拒绝（证据：`hvx/r24t/t1.c`、`hvx/r24t/o1/t1.lowering.json`）。把 X-C 推广到 HVX 需要把 R24 接到 `Lowerer` 路径，改动大且没有验收单元，所以本轮不做。

## 需要监督者裁定

1. **vtanh QCP 超限**（见结论）：是否批准更长上限重跑，或改为由 W13 自己带真实合同库跑。
2. **G-R24w（队列第 9 项）未做**：要求 R24 接受写入按值向量形参（`const T *qcpp_x` 加局部拷贝），"所有启用 X-C 的 ISA"。若要放进 v1.12，请确认，我作为 v1.12.1 追加。
3. NEON X-C 默认关、以 `config-neon-xc.json` 发布，是否合适。
4. 脚手架合同（`qcpo_*` 声明，lane 函数是不透明 Extern）**不是**合同库，只用于验证符号执行能跑；W13/W15 需要写自己的真实合同和注解，`where` 注解可去掉。
5. 本轮不含 R34（G3）、R35、R36、G1、G5。

## 重试与问题

- 重试：fixture 注释位置（QCP 合同注释要放在声明符与 `;` 之间）；gcc 差分加 `-Wno-error=implicit-function-declaration`；两个被 heredoc 弄坏 `!`/`(?!` 的文件用 Edit 修复；一次内层 `nohup &` 后台作业死掉后改为外层后台；会话中断后重跑了 R23/R27/R29/X-C 块、x86 六组（与旧链并发时的中间比较结果作废，最终结果取全部作业结束之后）和 vtanh QCP（run3）；`mutants112.sh` 原先指向 v111 基线，改为 v112 后才跑。
- 问题：vtanh QCP 在输出 Coq 文件阶段没有完成；`.sacgen.tmp` 只有 114688 字节，无法判断进度。会话中断后旧后台作业仍在运行，与我的重跑写同一批日志，已在重跑结束后重新读取最终文件。

---

# 第 8 轮：rvv_ptr_lower v1.11（R23b + R33 + R37 + NEON 打开 R29）

> 编号说明：本轮为 W06 的 HVX 目标新增的向量 store 规则，起初在我的草稿里叫 R34，与监督者队列里的 R34（G3，float 字面量比特模式）、R35、R36 冲突。已改名为 **R37**（规则名、夹具名、变异名、README、docstring 一并更换，全部重跑）。队列里的 R34/R35/R36、G1、G5、X-C 扩展 NEON/HVX 本轮都**没有**做，建议另开 v1.12 一轮。

## 结论

**完成，但有一项验收只部分达成，需要监督者决定。** v1.11（版本串 `rvv_ptr_lower 1.11.0`，基线仓库 v1.10 = `work/rvv_ptr_lower-v110/`，工作副本 `work/rvv_ptr_lower-v111/`）实现了 R23b、R33、NEON `enable_r29`，另外按验收要求新增 R37（HVX 向量 store）。

- **R23b：达成。** RVV `f32-gemm-minmax`、`f32-igemm-minmax` 由"被 R23 拒绝"变为 rc=0；两者都做了 QEMU RISC-V（VLEN 128/256/512）差分，gemm 的 `validate.py` 三项全 True；igemm 的 `validate.py` 给出 CHECK（`difftest_identical=False`），原因是 harness 打印的 `indir` 数组是指针值（原版和改写版两个二进制的链接布局不同），把它改成"相对 `arows[0]` 的偏移"后三个 VLEN 的输出逐字节相同（`logs/validate-igemm-norm-v111.log`，`scratch/igemm_norm.py`）。NEON `f32-maxpool`、`f32-argmaxpool`（三目里的 `*p++`）仍被拒绝，符合要求。
- **R33：达成（夹具层面），真实 vabs `--preprocessed` 单元未通过。** R33 的 18 个夹具、13 个变异全部通过（夹具含删除后的后置检查：不能留下悬挂调用或隐式声明）。真实 `x86/preprocessed/f32-vabs-avx.exp.c` 在 v1.10 和 v1.11 下都是 rc=1，首条拒绝同为 `R31: the address of a vector variable is taken outside the lowered call forms`（`x86/o110`、`x86/o111` 的 lowering.json）；我之前的诊断是剩余的阻塞来自宏展开出的 intrinsic 代码（`CStyleCastExpr` 等），需要新规则（暂称 R35），**没有实现，见决策项 1**。
- **W06 HVX 目标 `x8-lut-hvx-vlut32-u128.c`：达成。** R23b 之后仍有一处 HVX 向量 store（`*((HVX_Vector*)output) = vy;`）阻塞，新增 R37 解决：rc=0，QEMU Hexagon v67 对原版差分 16800 例 0 不一致（`logs/hvx-lut-diff.log`）。
- **NEON R29：达成。** `isa.neon.enable_r29 = true`，R30 保持关闭；RVV/HVX/x86 的输出不变。NEON 40 个 kernel 中 **20 个出现 R29 事件**，其余 20 个逐字节与 v1.10 相同。

## 最终命令与结果

| 项 | 命令 | 结果 | 日志 |
|---|---|---|---|
| 规则夹具全集（271 例，按前缀分 16 块并行） | `bash regress/rtfull111.sh` | **271/271**，16 块 rc 全 0（改名与限额之后重跑；旧的 `rtfull111-R34.log` 移到 `logs/pre-rename/`） | `logs/rtfull111-summary.log`、`logs/rtfull111-<前缀>.log` |
| 变异（52 个） | `bash regress/mutants111.sh`，R34→R37 改名和每进程限额之后在最终文件上整体重跑 | **52 BITES / 0 NO-BITE，0 个 TIMEOUT/OOM 命中** | `logs/mutants111.log`、`regress/mutants111/mutants.json`（含 `limit_hits` 字段）；改名前的结果 `logs/mutants111-r34pointee.log` 仅作历史记录 |
| 变异的替换串唯一性检查 | `regress/mutcheck.py`（每个 `old` 恰好匹配一次，`CFG::` 前缀作用于 config.json） | 52 检查，0 错 | 已在第 8 轮中间运行 |
| RVV 35 + NEON 40 回归 | `bash regress/go.sh rvv_ptr_lower-v111 regress/out-v111e logs/regress-v111e.log`；`python3 regress/compare111.py regress/out-v110 regress/out-v111e` | `exit=0`；对 v1.10：235 个文件逐字节相同、64 个不同（20 个有 R29 事件的 NEON kernel 各 3 个文件 = 60，加 RVV gemm/igemm 的 lowering.json 与 stdout 共 4 个）、7 个新增（gemm/igemm 新生成的 lowered.c、两个 ops 头文件，以及 igemm 的 normalized.c）；对中间输出 `out-v111d`：306 个相同、0 不同 | `logs/regress-v111e.log`、`logs/out-v111e-vs-110.cmp`、`logs/out-v111e-vs-d.cmp` |
| x86 五个 kernel | `bash x86/run_x86_111.sh rvv_ptr_lower-v111 x86/o111`；`bash regress/cmpx86_111.sh` | 五个 kernel rc=0、确定性、幂等；对 v1.10 逐文件相同（`identical_files=5 different=0 extra=0`，版本串除外） | `logs/x86-run111.log`、`logs/x86-cmp111b.log` |
| HVX 五组输出 | `bash hvx/rerun_r37.sh`（regen111 + r23b_w06 + run_lut，改名之后重跑） | 对 v1.10 全部逐字节相同（5/5/4/4/2 个文件，0 不同）；`o17pp` 仍 rc=1（与 v1.10 相同的 5 条拒绝，F1–F3 未做） | `logs/hvx-regen111-r37.log` |
| W06 HVX x8-lut | `bash hvx/r23b_w06.sh`；`bash hvx/diff/run_lut.sh`（改名之后重跑） | rc=0（rewrites=27，R37 事件 2 个）；qemu-hexagon v67 差分 **16800 例，0 不一致** | `logs/hvx-r23b-r37.log`、`logs/hvx-lut-diff-r37.log` |
| NEON R29 事件 kernel 的 qemu-aarch64 差分 | `bash regress/valneon111.sh rvv_ptr_lower-v111 …`；rdsum 两个用 `scratch/vn_math/`（私有副本，只多一个 `-include math.h`） | 见下"NEON R29" | `logs/valneon-r29.log`、`logs/valneon-rdsum.log` |

## 修改清单（只在 `work/` 内；仓库工具未动）

- `rvv_ptr_lower-v111/rvv_ptr_lower.py`（sha256 `2d3b75bb832151439fe9e1eab26bc0b4b6937527d404846cdd573d0146fe87ba`）：
  - **R23b**（所有 ISA）：R23 推广到一条语句内多处 `*p++`、调用实参里的站点、`=` 左端、多声明符（每个声明符恰一处）。条件见 README。
  - **R33**（x86，`--preprocessed`，需要 `enable_xc` 且 `enable_r33`）：redirect 之后删除单元内 intrinsic wrapper 定义。
  - **R37**（`--isa hvx`）：`*((VT *)p) = v;` → `qcp_p_store_VT_elem(p, &v);`。
  - **NEON R29**：见下。
  - 其他：R20 候选放宽；R31 向量字段 record 只在被提到时拒绝；`xc_postcheck` 隐式声明检测修复。
- `config.json`（`ff9fd63fe98842544644a05d59d1571aa34472ed04d66fd741906036965eadce`）：NEON `enable_r29: true` 加 NEON `pure_regex`；`enable_r30` 仍 false；x86 `enable_xc`/`enable_r33` true；`comment` 字段已更新。
- `README.zh-CN.md`（`fe62d8e3f1dea845969278c71148a403a112e4fc4c3b63f13c1a9c50b23ae236`）新增 v1.11 一节，更新处理顺序、配置开关、HVX store、rule_tests 清单。
- 夹具：`rule_tests.py`（`1715ca47d986cc58f46b32f6c4ccc431123e2ceb1e4e7b559fe63873c956e5a0`，最终版：每个工具子进程 120 s 超时 + 8 GiB 地址空间上限）加载 `rule_tests_v19.py`、`_v110.py`、`_v111.py`（R23b/R33）、`_v111b.py`、`_v111c.py`（NEON R29）、`_v111d.py`（R37）。夹具文件 sha256：`_v111` `b76abd7865d7d1f9cb2dcde04e1b06769b4bde451fbb253890daf643987f2d99`、`_v111b` `5f8c5a15424a39abf9945fa13fae829d62df6f5322d5f163ee90f902d75509e3`、`_v111c` `99a047e0d06bf580e8c9e2d0535eebec51c1f8be3718f3dbbe8687c884ac899e`、`_v111d` `59e2d2896af3a77baa864f7890acd326922d807d06da560b5191053b492ce167`。
- 变异：`regress/mutants111.py` + `_extra.py` + `_neon.py` + `_r37.py`（原名 `_r34.py`，随规则改名）。`mutants111.py` 最终 sha256 `316ed90adb8cdafb6bd8d3b8c8b20f2abfa294a3115d58e19e62fd4eb6682f7f`；`mutants111_r37.py` `649653ffa488fc581d3c69a80519987c8a9d237bf92e05ddda758c5843c6b2fb`。
- 夹具总数 194（v1.10）→ **271**（+77）。

## 条件、夹具与变异

每个拒绝条件一个夹具、一个会失败的变异；有多层独立检查的条件，变异同时关掉所有层（脚本里每个变异的说明写明关了哪几层）。

- **R23b**（15 个变异）：站点在 `?:`、`&&`/`||`、逗号、`sizeof`、被调用者位置；同一指针出现两次；声明符里不是恰一处；左端站点必须是整个左值；语句形状；取地址、volatile、静态/全局指针；前置与后置的位置。
- **R33**（13 个变异）：词汇表、入口不删、always_inline、内部链接、pinning 属性、标量签名、签名条件与悬挂调用后置检查同时关闭、引用检查、第二遍 R20、`enable_r33` 开关、"仅 `--preprocessed`"、"仅 `enable_xc`"。
- **R20 放宽**（2）、**R31 record 放宽**（5）。
- **NEON R29**（10 个变异，全部 BITE）：StmtExpr 宏、宏体内 StmtExpr（`ext`）、宏内局部赋值豁免（含"任何目标都豁免"）、plain 宏、含调用的宏展开体、带全局写的用户 StmtExpr 宏、`visit` 跳过宏体、`pure_regex` 后缀条件、NEON profile 的 `enable_r29` 开关。
- **R37**（7 个变异，全部 BITE）：const 指针、地址副作用、地址里的向量代码、指向类型、语句识别钩子、头文件生成的 store 分支、值必须是 operand。

## NEON R29（关键点与证据）

- 有 R29 事件的 20 个 kernel：`f32-conv-hwc2chw`、`f32-dwconv2d-chw`、`f32-f16-vcvt`、`f32-raddstoreexpminusmax`、`f32-vlrelu`、`f32-vrndne`、`qd8-f32-qc4w-gemm-minmax`、`qd8-f32-qc8w-igemm-minmax`、`qs8-f32-vcvt`、`qs8-qc8w-gemm-minmax-fp32`、`qs8-rdsum`、`qs8-vadd-minmax`、`qs8-vcvt`、`qs8-vlrelu`、`qs8-vmul-minmax-fp32`、`qu8-f32-vcvt`、`qu8-rdsum`、`qu8-vadd-minmax`、`s8-vclamp`、`u8-vclamp`。其余 20 个逐字节相同；RVV 35 个中除 gemm/igemm（R23b）外全部逐字节相同。
- **qemu-aarch64 差分（原版 vs 改写版，同一 harness）**：19 个 kernel 输出逐字节相同；`qd8-f32-qc8w-igemm-minmax` 上游没有 harness（`NO-HARNESS`，只做了语法/确定性/幂等检查）。其中 `qd8-f32-qc4w-gemm-minmax`、`qs8-qc8w-gemm-minmax-fp32` 的原版在 RVV 布局的 harness 下自己打印 `FAIL`，所以 PASS 判定无意义，比较仍是"输出相同"。`qs8-rdsum`、`qu8-rdsum` 的原 harness 在 aarch64 上因缺 `math.h`（`floor` 隐式声明）编不过，不是改写造成的；私有副本只加 `-include math.h` 后两者输出相同且 PASS（`logs/valneon-rdsum.log`）。
- **E3-22（W02 NEON u8 源）**：`--isa neon` 的输出与 W02 手工提升的形状相同（4 处 × 2 个临时变量）；差别只有两点：我们的临时变量带 `const`，以及工具不产生 NEON R30 的 `where` 注解（W02 手写了，工具里 NEON R30 仍关）。输出在 `scratch/e322/`。
- **StmtExpr 宏**：NEON 立即数 intrinsic（`vshrn_n_*`、`vshlq_n_*`、`vmlal_lane_*`、`vsetq_lane_*`、`vgetq_lane_*`、`vst1*`）展开为 `__extension__ ({...})`，按逻辑宏调用处理；宏内局部赋值豁免；无副作用的函数式宏（`UINT32_C`）算 plain。
- **宏嵌在宏实参里**（`walk` 看不见）：整条语句除此之外没有要提升的东西时，原样保留且不产生事件（没有移动任何东西，所以是安全的）；同一语句里还有可见的嵌套调用要提升时拒绝。
- **`visit` 跳过宏展开体里的复合语句**：仅作用于 R29；R30 不变且在 NEON 上关闭。这一处修复了"overlapping edits"。

## 监督者决策项

1. **真实 vabs `--preprocessed` 单元（R33 的验收之一）仍被拒绝。** R33 本身按批准的规格实现并通过全部夹具，但真实单元的剩余阻塞是宏展开出的 intrinsic（我本轮的诊断；监督者的 v1.12 队列把这项记为 G5：R33 删完 intrinsic 定义后，清理 clang 头里的辅助 struct/typedef，仍被引用则拒绝——G5 已批准，v1.11 未做）。推荐：先批准规则草案再做——对"宏展开体里按值向量的 intrinsic 调用"按逻辑宏调用处理，与 NEON R29 对 StmtExpr 宏的做法一致；或者放弃 `--preprocessed` 路径，因为不预处理的路径五个 kernel 都已通过。
2. **R23b 的保守边界。** 单个声明符或单条赋值里可有多处站点，前提是各站点的指针互不相同、每个指针在语句里只出现一次（`x = h(*p++, *q++)` 接受；`*p++ + *p++`、同一指针出现两次拒绝）；多声明符声明里每个声明符必须恰有一处（零处或两处都拒绝）。三目、`&&`/`||`、逗号、`sizeof`、被调用者位置、控制语句头部仍拒绝，所以 NEON maxpool/argmaxpool 仍被拒绝。请确认这个边界。
3. **R33 的窄化：** 只删 always_inline 的 static/inline wrapper，且签名里有按值向量（标量签名的不删，删了也没有收益）。名字必须匹配 `pure_regex`/`heap_write_regex`，其余保留。
4. **R33 只在 `enable_xc` 下运行**，无 X-C 时是惰性的；只用 clang 预处理（不依赖 gcc `-E`）。
5. **三个顺带修复/放宽**（都有夹具和变异）：`xc_postcheck` 的隐式声明检测（旧判据在 wrapper 被删除后漏报，是潜在缺陷）；R20 候选放宽到 static 且 inline 或 always_inline；R31 向量字段 record 只在被提到时拒绝。
6. **R37 是验收要求之外新增的规则**：W06 的 HVX 目标在 R23b 之后仍需要它（`*((HVX_Vector*)output) = vy;`）。条件：非 const 指针，指向字符类或 `void`，地址里无向量代码、无副作用；值是变量、intrinsic 调用或 load（后两者先提升）。生成的宏是 `(*((VT *)(qcp_a0)) = *(qcp_a1))`，原型是 `void qcp_p_store_VT_elem(elem *, const VC *)`。语义依据：存向量与"把 `*qcp_a1` 的 128 字节写到 `*qcp_a0`"相同，与 load 规则对称。需要 HVX 合同库增加对应的 `qcp_p_store_*` 合同。`*output++` 由已有规则（R23）规范化。请审核。
7. **NEON `pure_regex` 及其信任假设：** `^v(?!st)[a-z0-9_]+_(?:[suf]|bf|p)(?:8|16|32|64)(?:_x[234])?$`；不含 `__builtin_neon_`；`vst*` 属于写堆名单且先检查。假设：名字匹配的宏/函数是纯的，每个实参只求值一次（名字白名单，不分析宏体）。请确认。
8. **R29 对 StmtExpr 宏、宏内局部赋值、plain 宏的放宽**，以及"宏嵌在宏实参里时不动或拒绝"的行为（见上）。
9. **NEON R30 `where` 注解不由工具产生**（W02 手写）。要不要把 NEON R30 做成规则，由监督者定；现在 E3-22 的提升形状与 W02 的手写一致。
10. **`f32-vabs-avx.exp.c`（预处理）在 v1.10 和 v1.11 都被拒绝**（见决策项 1）。
11. **igemm 的 harness 判定：** 原版 NEON 在 RVV 布局 harness 下自己打印 `FAIL` 的情形（`qd8-f32-qc4w-gemm-minmax`、`qs8-qc8w-gemm-minmax-fp32`），差分有效但 PASS 判定无意义；RVV igemm 的 `indir` 要做地址规范化才能比较（见上）。
12. **夹具的 idempotence 步骤：** hvx/rvv 夹具和 `--entry` 夹具跳过该步骤（与 v1.10 相同的脚手架约定）；这些规则的幂等性由 per-kernel 的 `--lowered-input` 重跑（x86）和回归的确定性检查另行覆盖。
13. `regress/out-v111b` 是被取代的中间输出；规范输出是 `out-v111e`（与 `out-v111d` 逐字节相同）。

## 发现的问题

- 没有发现 QCP 缺陷（本轮没有跑 QCP）。
- 发现的工具缺陷（均已修复）：`xc_postcheck` 的隐式声明漏报（决策项 5）；`r29` 的 `visit` 把宏展开体里的复合语句当语句处理，产生"overlapping edits"。
- 未做：NEON `qd8-f32-qc8w-igemm-minmax` 无 harness，只有语法/确定性/幂等检查；G5（R33 扩展，见队列）；NEON R30。

## 重试与踩坑（如实列出）

- 一条 Bash 命令里的 heredoc 把 `!=` 写成 `\!=`，apply 脚本在写文件前失败；改用 Write 工具写脚本。
- `enable_r33` 的开关首版漏判（夹具抓到后修复）。
- 一个变异的替换串匹配两处（"ambiguous pattern"）导致变异脚本崩溃；改成唯一匹配并加 `mutcheck.py` 逐个检查。
- 一次 `sed` 改日期笔误，已改回。
- NEON R29 首次运行出现拒绝；修复 StmtExpr 宏处理后多次重跑 40 个 NEON 回归（输出目录 `out-v111`、`b`、`c`、`d`，最终 `e` 与 `d` 相同）。
- 去掉了 NEON `pure_regex` 里的 `__builtin_neon_`（过宽）。
- "overlapping edits"：宏展开体里的复合语句被当语句处理，在 `r29.visit` 里跳过后修复。
- 夹具返工：NEON 拒绝夹具 09 因缺可见的嵌套调用被误接受，改夹具并新增"hidden inside macro-intrinsic arguments"的"not applied"夹具；`neon_pos_check` 的事件计数预期错（一条语句一个 insert 事件，不是一个临时变量一个）；R37 的拒绝夹具"stored value is a load"被接受（load 是合法的 operand），改成三目拒绝并新增 load 作值的正例。
- 本轮变异首次整体运行：`R37: any pointee type` 一条 NO-BITE，原因是该变异的 `only` 列表漏了 `HVX rejected: vector load through an int pointer`（夹具名以 `HVX` 开头，未被 `--only R37` 选中）；改了变异文件（现名 `mutants111_r37.py`）后单独重跑，BITES；最终文件上的整体重跑见上表。
- 第一次尝试把整体变异放进后台时用了 `nohup … &`，调用结束时被杀（日志仍是旧文件）；改成 `run_in_background` 直接跑 `bash regress/mutants111.sh` 后正常完成。
- **监督者通知（2026-11-07 19:45Z，变异测试吃内存）：** 我这边的变异原先只在整个 `rule_tests.py` 外面套 `timeout 2400` 加 40 GiB，单个夹具里的工具子进程没有各自的上限。已改：`rule_tests.py` 里所有工具子进程统一走 `run_tool`（120 s 超时、8 GiB 地址空间上限；超时、内存错误、信号退出都算该夹具失败，原因标 `TIMEOUT:` 或 `OOM/CRASH:`），gcc 编译 120 s、运行 60 s 超时；`mutants111.py` 在输出和 `mutants.json` 里单列 TIMEOUT/OOM 命中（本次 0 个）。开跑前确认没有旧的变异进程；本轮结束时没有残留的 mutants/rule_tests/rvv_ptr_lower 进程。外层的 `timeout 2400`、40 GiB 保留作保险。
- **R34 → R37 改名（编号冲突）：** 见本节开头的编号说明。改名只替换规则名字符串（规则名、夹具名、变异名、README、docstring、脚本），代码逻辑未动；改名后重跑了 271 例全集、52 个变异、HVX 回归、W06 目标和 QEMU Hexagon 差分。RVV/NEON/x86 的整体回归（`regress-v111e`、`x86-run111`）是改名前跑的，这些 kernel 没有 R37 事件，只有版本串以外无差别的工具改动，所以没有重跑。
- 一次对 `pkill -f` 的清理命令把自己的 shell 杀掉（退出码 143），未发现残留进程；本轮所有后台任务均已正常结束。

---

# 第 7 轮：rvv_ptr_lower v1.10（X-C：x86 向量出参化，含 R24；R31 / R32 / R24）

## 决策项（监督者请先看这里）

1. **`--preprocessed` 输入的 x86 vabs 被 R31 拒绝。** 预处理后的单元把 `_mm256_*` 内联定义（外部链接的函数体）放在单元里，工具不能把它们当作内建来改写。候选规则：redirect 之后，丢弃单元内"内建词汇表"函数定义（名字属于配置的 intrinsic 名单、且函数体不被其他代码引用）。本轮**没有实现**，需要你批准语义（这些定义是 gcc 头文件的 `always_inline` 包装，删除它们等于信任 intrinsic 合同，与不预处理的路径一致）。普通（非预处理）路径上五个 kernel 都不受影响。
2. **x86 默认：X-C 开、R30 关、R22 不适用。** R29 照旧。旧夹具（R21/R22/R29/R30）改用"X-C 关"配置运行（`rule_tests_v19.py` 里 `_cfg`/`V19_CFG`），v1.9 的 x86 行为用 `--config regress/x86-legacy-config.json`（`enable_xc=false, enable_r30=true`）可原样复现（三个 kernel 逐字节相同，见回归）。
3. **叠层防御与变异。** X-C 的若干条件有两到三层互相独立的检查（例如"向量地址"有地址检查、不支持表达式检查、参数必须是变量检查）。单关一层变异不会失败。我做了"组合变异"：同时关掉该条件的所有层，夹具才应当失败（脚本里每个变异的说明写明关了哪几层）。其中变异 11（宏内嵌套）关掉全部层之后，工具会进入死循环，rule_tests 的 300 s 工具超时把它记成失败（这也说明那层检查是必要的）。请确认这种"组合变异"的口径。
4. **静态向量局部变量**（`static __m256 v;`）：由更早的 STATIC 条件拒绝，不是 X-C 自己的新条件，夹具 20 期望规则 `STATIC`。
5. **`args_text` 里"同一向量变量出现两次"的判断**是防御性的：用 `qcp_copy`/临时变量时已经保证语义，夹具 `X-C positive: the same vector variable twice as operands` 覆盖正例；没有对应的拒绝夹具，也没有变异（该分支不是拒绝条件）。
6. **QCP 整体符号执行：成功一次（vsigmoid u16，见下）。** 但需要一处 W10 合同的修改：`qcpo__mm_storel_pi` 的 Ensure 里用 `((float *)p@pre) + 2` 代替 `p@pre + 1 * sizeof(__m64)`，原因是源码中 `(__m64*) output` 之后 `output += 2` 是 float 指针算术，QCP 无法把 `pointer_offset(.., 1, sizeof __m64)` 与 `pointer_offset(.., 2, sizeof float)` 对上。这是合同（不是工具、不是源码）的修改，请交 W10 / 监督者审核，intrinsic 合同库需要采纳。
7. **R28 输出 `1e-6` 这样的科学计数法字面量**，W10 手写 kernel 用的是纯小数。QCP 接受科学计数法（t3 通过）。
8. 五个 x86 kernel 中**没有任何一个含有 R24 的目标**（带向量形参/返回值的 static 函数），所以 R24 只由夹具覆盖（`converted_functions: 0`）。

## v1.10 结论

**完成。** X-C（R31/R32/R24）按批准的规格实现，版本串 `rvv_ptr_lower 1.10.0`，基线是仓库 v1.9（`work/rvv_ptr_lower-v19/`）。除决策项 1（`--preprocessed`，未实现）和决策项 6（W10 合同修改）外，交付项全部达成。

- 规则夹具 **194/194**（v1.9 的 150 例 + X-C 44 例：10 个正例 / 对照 [x86 默认、X-C 关、NEON 不受影响、别名对照、临时变量、R24 等]、33 个编号拒绝夹具 [00–32]、1 个"非 x86 ISA 上开 enable_xc"的拒绝夹具）。
- **22 个"只关掉一个条件（或同一条件的全部层）"的变异全部被夹具抓到**（`BITES` 22，`NO-BITE` 0）。
- RVV/NEON/HVX 回归对 v1.9：**299 个输出文件逐字节相同**（版本串 1.9.0→1.10.0 除外），0 个不同；HVX 五组输出逐字节相同；x86 用 legacy 配置复现 v1.9 的三个 kernel 输出逐字节相同。
- x86 五个 kernel（vsigmoid u16、velu avx2 lut4、vabs avx、W07 `qs8-vprelu-avx2-u16`、W06 `x8-lut-avx2-u128`）：`--isa x86` 全部 rc=0，确定性（两次输出逐文件相同）、幂等（`--lowered-input` 再跑 0 次改写，输出逐字节相同）。
- 宿主 gcc 差分（AVX2+FMA，`-ffp-contract=off`，`-DQCP_XC_ALIASCHECK`，`-O0/-O2/-O3`）：21 组全部 `mismatches=0`；负控（篡改改写版）全部检出（x8lut 以段错误检出）。
- **QCP 前端整体符号执行成功一次**：vsigmoid u16 的真实 X-C 输出（加 W10 的函数合同、3 处循环不变式/断言、1 处 `where` 提示注释）`Successfully finished symbolic execution`，rc=0，用户态 CPU 1349.6 s（机器负载 165–385，墙钟 1397.7 s）。没有做 VC 证明。

## v1.10 工作位置与不变量

- 工作副本：`work/rvv_ptr_lower-v110/`（从仓库 v1.9 复制）。与 v1.9 的差别：`rvv_ptr_lower.py`（`XC` 类、`xc_postcheck`、`gen_xc_header`、`gen_xc_proto`、`LENIENT`/`--lowered-input`、模块文档）、`config.json`（x86：`enable_xc: true, enable_r30: false`，其他 ISA 无变化，只有 comment 字段追加说明）、`README.zh-CN.md`（新增"v1.10：X-C"一节，含语义依据 1–5 与 `--preprocessed` 已知问题）、`rule_tests.py`（idempotence 步骤在有 `qcp_x86_ptr_ops.h` 时加 `--lowered-input`；工具子进程 300 s 超时；加载 `rule_tests_v110.py`）、`rule_tests_v19.py`（旧 x86 夹具固定到 legacy 配置）、新增 `rule_tests_v110.py`（X-C 夹具）。
- sha256（最终文件；`regress/final110.sh` 在它们上面跑完，开头记录在 `logs/final110.log`）：
  - `rvv_ptr_lower.py` `16d95282818eb4fc95c1624677ad5b940f62af02811dc64e1f982fb99179dfb0`（v1.9：`44e21088…8e3e`）
  - `config.json` `fb8cdc1135f89fa5cf15174dee0a82b318f173c1d2ccdc7070fec87311248581`
  - `rule_tests.py` `92cb48f86dd5f0c3614437d69890a48dce17c580557262da9f5de140b1a7d648`
  - `rule_tests_v19.py` `c124e5b60c2c9c42adafb7fb26708219b445bbddd6ebc49956270ec9b15ad881`
  - `rule_tests_v110.py` `1dc123c082b37eede77202ac7a8a3258146a201c6534d9789105f4f6672d8bc9`
  - `README.zh-CN.md` `7e509226ed1d5df03f291a5ff9faf37dbc4f31275fe09d5fe1cc2adaa40d859e`
  - `regress/mutants110.py` `035aa14fe2b725a591b18e29d939a1ec884cff30ba80861492b4b8e60b259aee`
- 未改任何 XNNPACK 源文件。W07 / W06 两个 kernel 的输入是逐字节拷贝：`x86/in110/qs8-vprelu-avx2-u16.c` `cf831bed1f15aada1370f5cab92afd2612ab1d59fbe1bfb128ee1337e05d8df8`；`x86/in110/x8-lut-avx2-u128.c` `49af599ef68be17c5e65e543261d30ef8281f702da056c5cf592c7f43b3e028e`。
- 改写输出 sha256（`x86/o110/<名>/*.normalized.c`）：sigmoid `2344aa737155410b0a7da18c9b831d65dc94c185c078388b009019261695dfc7`；velu `6cf5352e510bc76fec529620a731b635ba45505ee4697054a0a39fadd026ce99`；vabs `afc8f8bf503ab36b2aa02d211b07f0bb179ff4a5149a9f1ac4385c6a21833825`；vprelu `0750f9638183d4eb8cc937b97d3feaf92ecc106ab3ae84ec479be7df9c370472`；x8lut `ad4106b13df4511e5bd6cdca0020ca6980ae84aaf68ff0156fcd0e7dad2e640b`。
- 阶段顺序：R12、R20、R25、R23、normalize（R14–R19、R27）、R28、R29、R21、X-C（x86；X-C 关时回到 R30/R22），每个编辑阶段之后重新解析。

## 规则与实现

| 规则 | 内容 |
|---|---|
| R31 | `T v = f(a,b,imm);` → `T v; qcpo_f(&v,&a,&b,imm);`；`v = f(..)` → `qcpo_f(&v,..)`；当 `v` 本身是操作数（读后写别名）时先写入临时变量再 `qcp_copy_T(&v,&t)`；store 类调用（无向量结果）把向量实参取地址传入。 |
| R32 | 向量变量拷贝 `a = b` / `T a = b` → `qcp_copy_T(&a,&b)`。 |
| R24 | 单元内 `static` 函数的向量形参 → `const T *qcpp_x`，向量返回 → 出参 `T *qcp_r`；`return e;` → 写 `*qcp_r` 后 `return;`；调用点同样改写。 |

每个改写事件进 `normalization.json`（规则 R31/R32/R24），`<stem>.lowering.json` 的 `xc` 键记录 `ops`（用到的出参化内建名）、`converted_functions`、`copies`。输出文件：`<stem>.normalized.c`、`normalization.json`、`<stem>.lowering.json`、`qcp_x86_ptr_ops.h`（宿主宏：`qcpo_f` 展开为真实 intrinsic，`-DQCP_XC_ALIASCHECK` 时出参与入参别名即 abort）、`qcp_x86_ptr_ops.proto.h`（只有原型，供 QCP 合同挂接）。

x86 五个 kernel 的改写事件：

| kernel | 总数 | R17 | R18 | R21 | R27 | R28 | R29 | R31 | R32 | X-C `ops` | `copies` |
|---|---|---|---|---|---|---|---|---|---|---|---|
| f32-vsigmoid-avx-rr2-p5-div-u16 | 302 | 1 | 0 | 2 | 12 | 10 | 104 | 172 | 1 | 24 | 2 |
| f32-velu-avx2-rr1-lut4-p4-perm-u32 | 293 | 2 | 1 | 38 | 7 | 15 | 48 | 163 | 19 | 23 | 2 |
| f32-vabs-avx | 44 | 0 | 0 | 0 | 0 | 0 | 0 | 44 | 0 | 5 | 0 |
| qs8-vprelu-avx2-u16 | 190 | 0 | 0 | 8 | 0 | 0 | 64 | 114 | 4 | 28 | 1 |
| x8-lut-avx2-u128 | 717 | 0 | 0 | 2 | 0 | 0 | 292 | 421 | 2 | 23 | 2 |

（R30 在 X-C 下关闭，v1.9 的 R30 `where` 注解不再出现。）

## 条件、夹具与变异（每个拒绝条件一个夹具、一个会失败的变异）

夹具在 `rule_tests_v110.py`（拒绝列表 `XR`，编号 00–32），变异在 `regress/mutants110.py`（22 个）。"组合"表示同时关掉该条件的多层独立检查。

| 条件 | 拒绝夹具 | 变异 |
|---|---|---|
| 向量调用不在控制头 / 条件 / 无花括号体内 | 00–05 | 1 个，抓 5 个 |
| 向量调用不在 `?:`、`&&`、`\|\|`、逗号、`sizeof` 之下 | 06–10 | 1 个，抓 5 个 |
| 不取向量变量地址（lowered 形式以外） | 11–13 | 2 个（单关地址检查，抓 13；组合：地址 + 不支持表达式 + 变量实参，抓 11–13） |
| 向量类型表达式只允许调用和普通变量 | 14–18 | 1 个组合（不支持表达式 + 形状 + 变量实参 + `?:` 检查），抓 14–18 |
| 一条向量声明一个声明符 | 19 | 1 个组合（单声明符 + 形状 + 声明位置） |
| 静态向量局部 | 20 | （旧 STATIC 条件，决策项 4） |
| 向量只在工具处理的位置声明（非 for 初始化） | 21 | 1 个 |
| 无向量类型文件作用域变量 | 22 | 1 个 |
| 无向量类型记录字段 | 23 | 1 个 |
| 向量调用结果不丢弃 | 24 | 1 个 |
| 无向量变量自赋值 | 25 | 1 个 |
| 宏内建的实参里无嵌套函数式宏 | 26 | 1 个组合（嵌套宏 + 调用形式 + 变量实参） |
| R24 向量形参不被写 | 27 | 1 个（赋值检查与遍历检查同时关） |
| R24 只转换 static 函数 | 28 | 1 个 |
| R24 不取已转换函数的地址 | 29 | 1 个 |
| R24 标量实参不引用向量形参 | 30 | 1 个 |
| R24 向量实参是普通变量 | 31 | 1 个组合（变量实参 + 不支持表达式） |
| R24 无带限定符的向量返回类型 | 32 | 1 个 |
| 结果变量是操作数时用临时变量 | 正例（别名对照、临时变量、x86 正例） | 2 个（去掉判断 / 总是用临时变量） |
| 向量拷贝用 `qcp_copy` | 正例 | 1 个 |
| R24 返回值写 `qcp_r` 并 `return;` | 正例 R24 | 1 个 |

语义依据在 `README.zh-CN.md` 的"v1.10：X-C"一节（共五点，逐条对应上表的条件；宿主头文件里的 `qcpo_*` 宏展开为真实 intrinsic，差分测试检验改写版与原版比特一致）。

## 命令、退出码、日志

工作目录 `work/`，Zig 缓存 `work/zigcache`。聚合脚本 `regress/final110.sh`（在后台运行，进度 `logs/final110.log`，末行 `== ALL DONE`）。

| 步骤 | 命令 | rc | 日志 / 输出 |
|---|---|---|---|
| 规则夹具（194 例，13 组并行） | `regress/rtfull110.sh`（每组 `rule_tests.py --only <前缀>`） | 13 组全 0 | `logs/rtfull-<前缀>.log`、`logs/rtfull110-summary.log`：R17 3/3、R20 3/3、R21 7/7、R22 2/2、R23 30/30、R25 8/8、R26 18/18、HVX 2/2、R27 26/26、R28 13/13、R29 25/25、R30 13/13、X-C 44/44 |
| 变异（22 个） | `regress/mutants110.sh` | 0 | `logs/mutants110.log`：22 个 `BITES`，0 个 `NO-BITE`；`regress/mutants110/mutants.json` |
| RVV/NEON/HVX 回归 + x86 legacy 复现 | `regress/regress110.sh` | 0 | `logs/regress110.out`、`logs/compare110.log`（`identical_files=299 different=0 extra=0`）、`logs/hvx-regen110.log`（五组各 different=0；预处理 HVX 的 `rc pp=1` 是预期的拒绝，v1.9 也一样）、`logs/compare110-x86.log`（三个 kernel 各 different=0） |
| x86 五个 kernel：改写、确定性、幂等 | `x86/run_x86_110.sh rvv_ptr_lower-v110 x86/o110` | 五个 kernel 各 0；`vabs-avx-pp`（预处理）为 1（预期，决策项 1） | `logs/x86-run110.log` |
| 宿主 gcc 差分 | `x86/diff/run110.sh x86/o110`（经 `scratch/difrun.sh`） | 0 | `logs/x86-diff110.log`：21 组（7 个配置 × `-O0/-O2/-O3`）全部 `mismatches=0`；用例数 sigmoid 28000、velu 140000、vabs u8/u16/u24 各 28000、vprelu 24000、x8lut 18000 |
| 负控 | `x86/diff/run110.sh x86/o110 tamper` | 脚本 rc 0，末行 `ALL rc=1`（预期） | `logs/x86-diff110-tamper.log`：velu 91853、vabs 25200/12800/18800、vprelu 23976 个不一致，sigmoid 2（与 v1.9 负控同为 2），x8lut 段错误（rc=139） |
| QCP 前端，整体符号执行 | `scratch/qtrial.sh t3` | 0 | `qcp-trial/t3/`：`q.log`（`Successfully finished symbolic execution`）、`cpu.out`（`real 1397.663 user 1349.602 sys 46.693`） |

## QCP 前端检查（vsigmoid u16，W10 `xp2` 合同）

- 方法：`gcc -E -P -CC -nostdinc kernel.c > unit.c`，`qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info --input-file=unit.c --coq-output-dir=q --coq-logic-path=Xp2 -slp <W10>/f32-vsigmoid-v2/proof/c/VsigAvx vsig_avx`，包 `timeout 1800`。
- `kernel.c` 的函数体与 x86 输出 `x86/o110/sigavx-u16/f32-vsigmoid-avx-rr2-p5-div-u16.normalized.c`（sha 见上）逐 token 相同（忽略注释和空白，`scratch/trial_verify.py`：422 行全等）。额外加进去的只有注释：W10 的函数合同、3 处循环不变式 / 断言（`scratch/mk_trial.py`）和一处手写 `where i = 7 - (batch >> 2)`（用在 `mask_table` 的 `loadu_si256` 上；X-C 下工具不再自动产生 `where`）。
- 输入：`frontend.h` `4b8467dcc309a8b0590bb3cf8d165205b5d44a04a7453fb072d56ded8659913f`；`decls.h`（t3）`9681e35b2301b92053b65626cefaedd48f8c951fd53e7a0edd763d76d6709552`；`kernel.c` `88ccc7152cb3d9f4f0a37021c5106a1a143209bf054a7a7fe749ae3197f21e5d`；`unit.c` `4ac743f8185720aa9aa11752bbdd3838864f16b939f835d3b411209101d10ede`。
- 三次尝试：
  | 目录 | `decls.h` | 结果 |
  |---|---|---|
  | `qcp-trial/t1` | W10 合同原样 | rc=1，用户态 CPU 700.9 s（墙钟 722.4 s）：主循环（16 / 8 路）与尾部一路走到最后的 `qcpo__mm_store_ss` 调用，在 `unit.c:654` 失败。原因：`qcpo__mm_storel_pi` 的 Ensure 用 `p@pre + 1 * sizeof(__m64)`，而源码在 `(__m64*) output` 之后做 `output += 2`（float 指针），剩余资源地址对不上 |
  | `qcp-trial/t2` | `storel_pi` 形参改成 `float *p` | rc=1，CPU 852.4 s（墙钟 885.9 s）：在 `unit.c:643:25` 报 `Incompatible argument passing`（调用点有 `(__m64*)` 强制转换，实参类型是 `__m64 *`） |
  | `qcp-trial/t3` | 形参保持 `__m64 *p`，Ensure 写 `FloatArray::undef_full(((float *)p@pre) + 2, m - 2)` | **rc=0**，CPU 1349.6 s（墙钟 1397.7 s；机器负载更高，用户态时间不可与 t1/t2 直接比）：符号执行完成 |
  最小复现在 `qcp-trial/m1`（`kernel.c` 只有 `storel_pi` + `output += 2` + `store_ss`；t1 合同失败，t3 合同通过，`scratch/qmini.sh m1 tailtest`）。
- 与 v1.9 比较：v1.9 的 x86 输出（by-value 结构体向量 + `where`）三个 kernel 都不能整体走完符号执行；本轮同一个 kernel 走完。velu / vabs 等没有做，因为 W10 的合同只覆盖 vsigmoid 的 intrinsic。
- 未做 VC 证明（任务不要求）。

## 修改清单

- 规则工具（`work/rvv_ptr_lower-v110/`，未触及仓库中的 `tools/rvv_ptr_lower`）：新增 X-C（R31/R32/R24）、`--lowered-input`（幂等再跑允许 `qcpo_*`/`qcp_copy_*` 名字和 `&vec` 实参）、`qcp_x86_ptr_ops.h` / `.proto.h` 两个生成文件；x86 默认关 R30、R22。理由：by-value 结构体向量使 QCP 符号执行超线性。
- 新增条件（均在上表）：每个都有拒绝夹具和变异。
- 新增 shim：无。没有新增公理、`Admitted`、合同库变更；唯一的合同修改是决策项 6（`storel_pi` 的 Ensure），在 `qcp-trial/t3/decls.h`，不是仓库文件。
- 未改任何 kernel 源文件，未手改工具输出。

## 发现的问题与下一步

- QCP：`(__m64*)` 强制转换与 `float*` 资源的偏移比较不能自动规约（`pointer_offset(p, 1, sizeof __m64)` ≠ `pointer_offset(p, 2, sizeof float)`），只能在合同里用 `(float *)` 强制转换重述（最小复现 `qcp-trial/m1`）。
- 工具：关掉"宏内嵌套"全部检查层后，对 `_mm256_cmp_ps(_mm256_cmp_ps(..), ..)` 的改写会死循环（变异 11，300 s 超时）。真实工具由 R31 的"函数式宏嵌套"条件和调用形式检查拒绝，无风险。
- 下一步建议：(1) 批准决策项 1 后实现 `--preprocessed` 的内建词汇表定义丢弃规则；(2) 把 `storel_pi` 合同修改并入共享的 x86 intrinsic 合同库；(3) 把 velu / vabs / vprelu / x8lut 的 intrinsic 合同补到 W10 同样的形式后，做整体符号执行（工具输出已备好，`x86/o110/<名>/`）。

## 重试与踩坑（如实列出）

- 第一次整套夹具运行被 `rtx.sh` 的 `timeout 1500` 截断（rc=124，且出现一次 R25 偶发失败，单独跑通过；原因是同时在改 `config.json`）；改为按前缀分 13 组并行（`regress/rtfull110.sh`），一次通过 194/194。
- 变异第一次 17 个抓到、5 个没抓到：叠层防御（见决策项 3）；改为组合变异后第二轮仍有 4 个不抓（还有第三层 / 第四层检查，用 `scratch/mutrej_all.sh` 逐个定位），补上 `VECARG`、`BAD`、`HANDLED` 后全部抓到。
- 变异运行多次因我误判"后台进程已死"而重复启动（Bash 每次调用有独立 PID 命名空间，`ps` 看不到别的调用里的进程），互相覆盖了 `regress/mut4/` 目录和日志；最后只保留单次启动的结果。变异 11 在去掉全部检查层后死循环，导致 `mutants110.py` 的 `capture_output` 一直不返回；改为输出写文件 + 工具 300 s 超时。
- 幂等步骤最初对所有 X-C 正例都失败（缺 `--lowered-input`）；夹具 05、20 最初期望不对（`while` 条件、STATIC）；`run_x86_110.sh` 最初没加 `--preprocessed`；若干 Bash 调用被拒（`$VAR`、heredoc 把 `!` 变成 `\!`）后改用脚本文件。
- QCP 试验 t1、t2 失败后才找到 t3 的合同写法（见上）。

---

# 第 6 轮：rvv_ptr_lower v1.9（R28 十六进制浮点字面量、R29 嵌套纯调用提升、R30 向量调用 `where` 注解）

## v1.9 结论

**完成，有几项需要监督者决定（见"监督者决策项"）。** R28、R29、R30 按批准的规格实现，版本串 `rvv_ptr_lower 1.9.0`，基线是仓库 v1.8（`work/rvv_ptr_lower-v18/`）。

- 规则夹具 150/150（v1.8 的 99 例，其中旧 R21/R22 夹具改用关掉 R29/R30 的旧配置运行；新增 R28 13 例、R29 25 例、R30 13 例）。
- 31 个"只关掉一个条件"的变异全部被夹具抓到（0 个 NO-BITE）。
- RVV/NEON/HVX 回归对 v1.8：290 个输出文件逐字节相同，其余 9 个文件都属于 3 个含 R28 事件的 kernel（f32-f16-vcvt 的 RVV 与 NEON、NEON 的 f32-raddstoreexpminusmax），没有含 R28 事件之外的差异，R29/R30 在 RVV/NEON/HVX 上 0 个事件。
- `--isa x86` 在 `f32-vsigmoid-avx-rr2-p5-div-u16.c`、`f32-velu-avx2-rr1-lut4-p4-perm-u32.c`、`f32-vabs-avx.c` 上 rc=0，确定性、幂等性成立；原版与改写版在宿主上做 gcc 差分（AVX2+FMA，`-O0/-O2/-O3`），零不一致；负控（把改写版里的 log2e 字面量改成 `1.4427f`）被检出。
- **QCP 前端：没有一个输出能整体走完符号执行**（见"QCP 前端检查"）。失败点全部是工具之外的已知问题（in-place 向量赋值 X-C、`mask_table` 的 `uintptr_t` 地址运算、循环缺不变式、harness 的 `Require` 不足），失败点之前的语句——含 R29 提升出的 `qcpv_hN` 和 R30 的 `where` 注解——被 QCP 接受。这是"符号执行走到哪里"的证据，不是证明包。

## v1.9 工作位置与不变量

- 工作副本：`work/rvv_ptr_lower-v19/`，从仓库 v1.8 复制。与 v1.8 相比：`rvv_ptr_lower.py`（版本串、R28/R29/R30、模块文档）、`config.json`（每个 ISA 新增 `enable_r29`、`enable_r30`；仅 x86 为 `true`，另改注释）、`rule_tests.py`（载入新夹具）、`rule_tests_v19.py`（新文件，R28/R29/R30 夹具）、`README.zh-CN.md` 不同。
- sha256（最终文件；`regress/final19.sh` 与 `regress/final19x86.sh` 都在它们上面跑完）：
  - `rvv_ptr_lower.py` `44e2108815ca968becb37851a39e8e0938e0c3d2be2ce79975822e57dacb8e3e`
  - `config.json` `269da1f9481143b9a364401f951ba0dfb3aa0d066f92442e0a6d72971c19f825`
  - `rule_tests.py` `9f02da359d476218a2e3224c52ed462760dbd7c5882e512c2d9324790a3c8e6b`
  - `rule_tests_v19.py` `cc9cc887fa6c98f565965dc3936b4230ec51d70c6b04caddf1c3b8d75f4b993f`
  - `README.zh-CN.md` `37fcabbd3ebebbae6ad0052d69e13e062d75b2e1bf6f6729223ec1b7674cac7b`
  - `regress/mutants19.py` `6903f7dc6a5b2f4608ad66da46224f8fe269fe527c858079adbb9e0b3703858c`
- 未改任何 XNNPACK 源文件（`benchmark/XNNPACK` 为 `867d5a34`）。原文 sha256：
  - `f32-vsigmoid-avx-rr2-p5-div-u16.c` `f9e48f3a95ae266270443c59dbec8c691fefe433c817f742c02182ef1bd7b912`
  - `f32-velu-avx2-rr1-lut4-p4-perm-u32.c` `70a7140b7227b7e139555ca9c273d549f42c00599d34ed3400f6fd184f4a1350`
  - `f32-vabs-avx.c` `398204d86d0cd3b609bc58394e73c8ce4c846cbcff187044fafaad465ceb5cf4`
- 改写输出 sha256（`x86/out19/<名>/*.normalized.c`）：sig-u16 `9fe10f18fd3eef8bcc23f2db9b66e363614d4d1a6913d1095135d374a6fc00be`；velu `4e91d5580b218cb6c32e13a8875640834faf4eac42050d0336bdf386f16940de`；vabs `0da8937f1b299586e6c5a444ea9712dd94b887d2ecab11c926ecd6d1283a4399`。

## v1.9 命令、退出码、日志

工作目录 `work/`，Zig 缓存 `work/zigcache`。验证分两个脚本（`final19.sh` 末尾的 x86 步骤第一次因参数缺失失败，见"重试"）：

| 步骤 | 命令 | rc | 日志 / 输出 |
|---|---|---|---|
| 规则夹具（150 例） | `scratch/r29/tests.sh final19`（即 `rule_tests.py --out scratch/r29/tout-final19`） | 0 | `logs/tests19-final19.log`：`150/150 cases as expected`；完整套件早先另跑一次 `logs/tests19-all.log`，结果相同 |
| 回归（35 RVV + 40 NEON + 预处理 / entry 组） | `regress/regress19.sh`（`go.sh` 加 `compare19.py`、`hvx/regen19.sh`） | 0（`pp=1` 是预期的预处理 HVX 拒绝，v1.8 也一样） | `logs/regress-v19.log`、`logs/compare19.log`：`identical_files=290 different_without_R28=0 different_with_R28=9 extra=0`；`kernels_with_R28=3 total_R28_events=15 R29_R30_events=0`；HVX 各组 `identical_files` 与 v1.8 一致、无差异 |
| x86 改写、确定性、幂等 | `regress/final19x86.sh` → `x86/run_x86_19.sh rvv_ptr_lower-v19 x86/out19` | 0 | `logs/x86-run19.log`、`logs/final19x86.log`：3 个 kernel 各 rc=0；6 个输出文件逐个与二次运行相同（NONDET 0）；对 `normalized.c` 再跑一遍 `rewrites=0`，输出相同（IDEM-DIFF 0） |
| x86 原版 vs 改写版差分 | `x86/diff/run19.sh <out19>` | 0 | `logs/x86-diff19.log`：velu 3 组（`-O0/-O2/-O3`）`cases=140000 mismatches=0`；sigmoid 3 组、vabs u8/u16/u24 各 3 个优化级别共 9 组，各 `cases=28000 mismatches=0`。共 756 000 次调用 |
| 负控 | `x86/diff/run19.sh <out19> tamper` | 脚本 rc 0，末行 `ALL rc=1` | `logs/x86-negctl19.log`：velu `mismatches=61`、sigmoid `mismatches=2`，每个优化级别都检出 |
| 变异测试（31 个） | `regress/mutants19.sh` | 0 | `logs/mutants19.log`：31 个 `BITES`，0 个 `NO-BITE`；各变异的工作目录 `regress/mutants19/mut_N` |
| 夹具 + QCP 前端检查 | 见下节 | — | `qcp19/` |

x86 三个 kernel 的改写事件（`normalization.json`）：

| kernel | 总数 | R17 | R18 | R21 | R27 | R28 | R29 | R30 |
|---|---|---|---|---|---|---|---|---|
| f32-vsigmoid-avx-rr2-p5-div-u16 | 279 | 1 | 0 | 2 | 12 | 10 | 104 | 150 |
| f32-velu-avx2-rr1-lut4-p4-perm-u32 | 249 | 2 | 1 | 38 | 7 | 15 | 48 | 138 |
| f32-vabs-avx | 22 | 0 | 0 | 0 | 0 | 0 | 0 | 22 |

## R28 / R29 / R30 每项条件：实现与测试

实现都在 `rvv_ptr_lower.py`：`hexfloat_decimal`、`r28`；`VecCalls`、`r29`；`r30`；接线在 `lower_file`（顺序 R12、R20、R25、R23、normalize、R28、R29、R21、R30，非 x86 时 R22）。夹具在 `rule_tests_v19.py`，名称以 `R28 `/`R29 `/`R30 ` 开头，`--only R29` 之类可单独运行；变异在 `regress/mutants19.py`。

| 规则 | 条件 | 正例 | 拒绝夹具 | 变异（只关该条件） |
|---|---|---|---|---|
| R28 | 值可精确表示（double 无后缀 / float 的 `f` 后缀） | x86 / neon / rvv / hvx 各一例：float 与 double、正负号、次正规数、极值、宏体字面量，改写版与原版比特相等 | 00 float 需 25 位尾数；05 double 需 54 位尾数 | double 精确性（读回同时关）→ 2 个夹具失败；float 精确性（读回同时关）→ 3 个（00、01、07）；只关精确性、读回保留 → 读回把拒绝变成 INTERNAL，夹具标签不符，2 个失败 |
| R28 | 范围（次正规格点以下、溢出） | 同上 | 01 `0x1p-150f`；02 `0x1p128f`；04 `0x1p-1075`；06 `0x1p1024` | 范围检查（溢出处理同时关）→ 2 个夹具失败（精确性检查已拒绝次正规格点以下的 01、04，所以这里主要是 02、06） |
| R28 | 类型：只有 float 和 double；后缀与类型一致；long double 拒绝 | 同上 | 03 long double | 关掉整个类型/后缀检查 → 1 个夹具失败（03）；**没有夹具能表达后缀/类型不一致本身**（clang 只给出一个一致的组合），见决策项 |
| R28 | 保留后缀 | 同上 | — | 去掉后缀 → 4 个夹具失败（预期至少 1） |
| R28 | 宏体里的字面量只改一次 | 宏体夹具 | 07 宏体里被使用的不精确字面量（R28） | 按位置去重关掉 → 4 个夹具失败（预期至少 1） |
| R28 | 读回逐比特比较 | 全部正例 | — | 数字计算被破坏 + 读回关 → 宿主比特不等；只破坏数字 → INTERNAL |
| R29 | 路径上没有 `?:`、`&&`、`\|\|`、逗号、`sizeof` | 嵌套 intrinsic、纯用户函数、宏 intrinsic（`_mm256_cmp_ps`）、store 保持最外层、R28 字面量在其中 | 00、01 `?:`；02 `&&`；03 `\|\|`；04 逗号；05 `sizeof` | `lc.bad` 检查 → 抓到 00–05 |
| R29 | 被调函数已知为纯 | 同上 | 06 写全局的用户函数；07 外部函数；08 写内存的用户函数 | 两处纯度检查同时关 → 5 个夹具失败（含 06–08） |
| R29 | 至多一个不纯调用，且在最外层 | store 最外层 | 12 第二个不纯调用；13 未知调用兄弟 | 第二处检查（第一处仍会拒绝嵌套向量被调函数，所以单关一处抓不到，见"重试"）→ 抓到 12、13 |
| R29 | 语句里无赋值、自增、复合赋值（顶层 `x = …` 除外） | 赋值、return 语句、返回值作实参 | 09 赋值；10 自增；11 复合赋值 | 关掉赋值检查 → 抓到 09–11；放开顶层赋值 → 抓到 |
| R29 | 不在控制语句的条件/头部/无花括号体 | — | 14 `if`；15 `while`；16 `for`；17 无花括号 `if` 体；18 `switch` | `CONTROL_KINDS` 检查 → 抓到 14–18 |
| R29 | 声明单个声明符；临时变量类型是普通类型名；无语句表达式 | 声明初始化式 | 19 两个声明符；20 指针结果类型；21 语句表达式 | 逐条关 → 抓到 19、20、21 |
| R29 | 只提升含向量的嵌套调用；深度优先、从左到右；最外层不提升 | 非向量嵌套调用 `sc` 不被提升 | — | 三个变异（范围放宽、顺序反转、提升最外层）都抓到 |
| R29 | 宏 intrinsic 实参里不得有替换体像调用的函数式宏 | — | R30 08（同一检查，由 R29 的语句分析给出 reason，R30 拒绝） | 宏变异 → 抓到 R30 08 |
| R30 | 向量实参都是普通变量 | `where` 绑定、标量实参不绑定、宏形参名、token 序列不变、比特相等 | 00 解引用；01 数组元素 | 去掉检查 → 抓到 00、01 |
| R30 | 一条语句至多一个带向量实参的调用 | — | 02 | 抓到 02 |
| R30 | 不在控制语句头部/无花括号体 | — | 03 `if` 条件；04 无花括号 `while` 体 | `CONTROL_KINDS` 检查 → 抓到 03、04 |
| R30 | 单声明符；无语句表达式；宏 intrinsic 不嵌在另一个宏 intrinsic 的实参里 | — | 05；06；07；08 | 逐条关 → 抓到 |
| R30 | 已有相同 `where` 则不重复；不同 `where` 则拒绝 | 等价 `where` 保持不变 | 已有不同 `where` | 两个变异（去掉拒绝、去掉幂等跳过）→ 都抓到 |
| R30 | 只加注释 | token 序列夹具 | — | 插入多余 token：自检开 → INTERNAL；自检关 → 结果不能编译；两种都抓到 |
| 开关 | 非 x86 不运行 R29/R30，R22 照旧 | — | `R30 not applied (neon profile)` | 回归：RVV/NEON/HVX 输出与 v1.8 一致 |

- 所有正例用宿主 gcc 编译原版与改写版，要求 stdout 与返回码相同（`exec_equal`），并对输出重跑一遍检查幂等。
- 旧 R21/R22 夹具改为在 `[R29/R30 off: v1.8 behaviour]` 配置下运行，保证 v1.8 的规则行为不变；R22 在 x86 默认配置下被 R30 取代，不再运行。

## QCP 前端检查

目的：只检查符号执行能否走完。harness 在 `qcp19/`，使用 W10 的只读 AVX 合同头（`W10/.../contracts/avx/frontend.h.in`、`decls.h.in`），由 `mk.py` 把合同形参名改成工具 `where` 里用的名字（`__a`、`__b`、`__c`、`__m`、`V`、`V1`、`V2`、`imm`），加一份简单函数合同；`#define restrict` 被 QCP 拒绝，所以去掉；`assert` 定义为空。结果（`qcp19/*.log`）：

| 输入 | 内容 | 结果 |
|---|---|---|
| `sigavx.c` | sigmoid u16 的整个改写版 | 前端到第一个循环内的 `_mm256_loadu_ps`（239:39）就停：当前断言只有 `n ≥ 1`、`batch ≥ 16·4`，推不出调用需要的 `FloatArray::full(input, 8, …)`，因为主循环需要不变式；不是工具输出的问题 |
| `sig_loop8.c`（`mk2.py`，主循环块的直线摘录） | 常量序言 + 8 路块 | 失败于 250:27：`vn = _mm256_sub_ps(vn, vmagic_bias)` 的 in-place 向量赋值，`record assignment: no target storage found`（W10 的 X-C） |
| `sig_loop16.c` | 16 路块 | 同上，277:29 `vn0 = _mm256_sub_ps(vn0, vmagic_bias)` |
| `sig_tail.c` | 尾部块 | 失败于 221:92：`_mm256_loadu_si256((const __m256i*) ((uintptr_t) &mask_table[7] - batch))` 的地址运算，合同的 `With` 变量 `i` 无法推出（W10 的 `mask_table`/`uintptr_t` 问题） |

结论：在失败点之前的语句里，R28 的十进制常量、R29 的 `const T qcpv_hN = g(...)` 提升、R30 的 `where` 注解都被 QCP 前端接受；X-C 与 `mask_table` 两项需要证明包层（合同或另一条规则，见决策项）。这里没有 R30 `where` 被 QCP 拒绝的例子。

## 重试与修正（都发生在最终文件之前或只涉及测试脚手架）

1. 5 个变异第一次跑时没被抓（NO-BITE）：fixture 缺口或变异设计错误（单关一处时另一处冗余检查仍会拒绝，或拒绝码被 INTERNAL 取代）。处理：补夹具（R29 14–17 改成没有赋值的形式，R30 06 改成 `int t = _mm256_movemask_ps(a) + ({ int u = 1; u; });`，新增 R30 08 宏夹具）、把冗余检查成组关掉、修正 R28 的期望。重跑 31/31 抓到。工具本身没有因此改动。
2. `run_x86_19.sh` 第一次的幂等性比较误报 IDEM-DIFF：幂等性输出的文件名是 `*.normalized.normalized.c`，脚本比较了错误的名字，已修脚本。
3. vabs 差分第一次找错输出目录（目录名是 `vabs-avx`），给 `one()` 加了 `dir` 参数。
4. `final19.sh` 第一次运行时，x86 步骤没给 `run_x86_19.sh` 传参数（NONDET/IDEM-DIFF 是脚本参数缺失导致的，`logs/x86-run19.log` 的第一版不可信），而且我在脚本运行时改了它，bash 读到被截断的尾部。规则夹具、回归、变异测试三步在改动之前已完成，结果有效；x86 步骤用独立脚本 `regress/final19x86.sh` 重跑（`x86/out19` 重新生成，日志 `logs/final19x86.log`）。
5. QCP harness 的调整：去掉 `#define restrict`、`assert` 改为空、Require 里加 `batch % sizeof(float) == 0 && batch == n * sizeof(float)`、`run.sh` 的相对路径改成绝对路径。`mm.sh`（宏中宏夹具）里 `ident(1)` 不是 `_mm256_cmp_ps` 需要的整常量，改成 `((x) + (int)(sizeof(int) - 4))`。
6. 完整夹具套件第一次后台运行的日志是空的（后台任务随调用结束被回收），改用前台重跑，150/150。

## 监督者决策项

1. **R28 比"四舍五入到 binary32"严格。** 不精确的字面量一律拒绝，不替用户选舍入方式。如要接受，需要批准一个舍入规则。
2. **`pure_regex` 是排除式。** x86 上不匹配 store/stream/maskmove/mem* 的 `_mm*` 都按纯处理；用户函数按 AST 判定（写全局、写内存、未知被调函数都算不纯）。
3. **`enable_r29`、`enable_r30` 开关。** 仅 x86 开。RVV/NEON/HVX 如要开 R30，需要对应合同库用同样的形参名。
4. **`where` 的形参名** 来自编译器头文件和宏参数表（`__a`、`__b`、`__c`、`__m`、`V`、`V1`、`V2`、`a`、`b`），合同库必须逐字一致。
5. **R30 相对 R22 的行为变化：** x86 上控制语句里的向量调用、一条语句里多个向量调用，不再被静默跳过，而是拒绝。
6. **R22 在 x86 默认配置下不再运行**（被 R30 取代）；旧 R21/R22 夹具改用旧配置验证。
7. **R29/R30 的若干检查互相冗余**（purity、CONTROL_KINDS 等），所以变异成组关闭；这不影响规则本身，只影响变异的写法。
8. **没有夹具能表达 R28 的后缀/类型不一致。** 该检查靠变异（关掉整个类型检查）和代码阅读保证。
9. **QCP 的 X-C（in-place 向量赋值 `x = f(x, …)`）** 需要一条类似 `qcp_copy_T` 的规则或合同层处理，W10 的 REPORT 有同样的结论；`mask_table`/`uintptr_t` 的地址运算也在证明包层处理。我不在本轮添加（R24 未实现）。
10. QCP 前端检查用了去掉 `assert`/`restrict` 的 harness，以及 W10 合同头里重命名过的形参，所以只能证明"符号执行走到哪里"，不是 QCP 接受整个输出。

## 发现的问题与下一步

- QCP 前端对 in-place 向量赋值、`uintptr_t` 掩码表地址运算的限制（上表）；循环需要不变式。
- XNNPACK 的 `f32-f16-vcvt` 与 `f32-raddstoreexpminusmax` 含十六进制浮点字面量，R28 现在会改写它们（RVV 与 NEON 共 3 个 kernel、15 个字面量），不再依赖 QCP 对十六进制浮点的解析。
- 下一步：监督者审阅决策项；批准后可把 `work/rvv_ptr_lower-v19/` 合入仓库；X-C 规则（暂称 R24 之外的新规则）待批准后再做。
- 进程：本轮结束时没有残留的 coqc/qcp（未运行 Coq；QCP 都是 `timeout 900` 的前台调用）。

---

# 第 5 轮：rvv_ptr_lower v1.8（只加 R27：删除空 asm）

## v1.8 结论

**完成，有几项需要监督者决定（见"监督者决策项"）。** R27 已实现，覆盖独立语句和整条宏调用两种形态；规则夹具 99/99（v1.7 的 73 例 + R27 新增 26 例）；18 个"只关掉一个条件"的测试用变体全部被夹具抓到；RVV/NEON/HVX 回归输出对 v1.7 逐字节相同（RVV/NEON 的 75 个 kernel 里没有任何 R27 事件，所以这部分回归只证明"没有影响其他规则"）；`--isa x86` 在目标 kernel（velu avx2 rr1-lut4-p4-perm-u32，vsigmoid avx2 rr1-p5-div u8/u16/u24/u32）上通过，确定性、幂等性成立，原版与改写版在宿主上做 gcc 差分（AVX2+FMA，-O0/-O2/-O3，共 15 组、756 000 次调用）零不一致，并有负控。

## v1.8 工作位置与不变量

- 工作副本：`work/rvv_ptr_lower-v18/`，从仓库 v1.7（与 `work/rvv_ptr_lower-v17/` 逐文件相同，已用 `diff -rq` 核对）复制。与 v1.7 相比只有 `rvv_ptr_lower.py`（版本串 `1.8.0`，R27，模块文档）、`rule_tests.py`（R27 夹具）、`README.zh-CN.md` 三个文件不同；`config.json` 与 v1.7 相同，没有新增配置项。
- sha256（最终文件，`regress/final18.sh` 在它们上面完整跑过；之后只改过 `regress/mutants18.py`，见"重试"）：
  - `rvv_ptr_lower.py` `6f2d3e5bf2ccfc3961acf5b1cdd9318399b6a519209b9d83bdd980a2030892b9`
  - `config.json` `9c2c2a260436fbba87914f1b59e2ba538bc1c6737a02f8d8914815424025e102`
  - `rule_tests.py` `f5a704f01e6aff4659385113602015ce3ca650e700056614f503ed550ab92bae`
  - `README.zh-CN.md` `598f48a32f94ddab99f41440ea965a5a7b40b2a710fd6a9ac140b37b42ad015d`
  - `regress/mutants18.py`（含 `mutants18b.sh` 重跑用的名称过滤）`f3ef4324eb48b9e373aa338f46e286707a8414f324fb33240ac1fc53023cfe5d`
- 未改任何 XNNPACK 源文件（`benchmark/XNNPACK` 为 `867d5a3447`）。原文 sha256：
  - `f32-velu-avx2-rr1-lut4-p4-perm-u32.c` `70a7140b7227b7e139555ca9c273d549f42c00599d34ed3400f6fd184f4a1350`
  - `f32-vsigmoid-avx2-rr1-p5-div-u8.c` `d03d248bc9020df4b6df383c222bbb313b96e0c0dca953a26feacc6e4c794467`
  - `…-u16.c` `b1cf34e1f1623b3cdeac834df512bb107f1682421f9b85708d75cb6a085db8d8`
  - `…-u24.c` `59be78498e9c881c97bd629a0180933fad7e9929de4069899ac2717b7a96f81a`
  - `…-u32.c` `d3f7800eb84d8d079d4058e847ab966889e591dbd85f77d0c9fe82f54a1ca1cf`
- 改写输出 sha256（`x86/out18/<名>/`）：velu `76430ee903b95b93101ca2d8cb0c5aa514309e11cc1f9fc6966ade7abf2b5685`；sig-u8 `e518bb0db528953421bcac122d5b1040ecffda0832a80da8caec136bcf28d639`；sig-u16 `fb4b051e0806e83e7cb79f7c68626377e34fc4301cbb28e67df6793024eafc03`；sig-u24 `00f2b0f3b3793c1e576cb90ab65df6dcae836a1a671b914c819490e1e6ce796f`；sig-u32 `6a48ea425f383cc96d1d261b43899ee5596a5ca9762319202a3142f5db7cedbc`。

## v1.8 命令、退出码、日志

工作目录 `work/`，Zig 缓存 `work/zigcache`。一次性验证 `bash regress/final18.sh`（后台运行，输出 `logs/final18.out`），各步骤如下：

| 步骤 | 命令 | rc | 日志 / 输出 |
|---|---|---|---|
| 规则夹具（99 例） | `regress/rule_tests18.sh` | 0 | `logs/rule-tests-v18.log`：`99/99 cases as expected`；各例目录 `regress/rule-tests-v18/` |
| 回归（35 RVV + 40 NEON） | `regress/go.sh rvv_ptr_lower-v18 regress/out-v18 logs/regress-v18.log` | 0 | `logs/regress-v18.log` |
| 对 v1.7 比较 | `python3 regress/compare18.py regress/out-v17 regress/out-v18` | 0 | `logs/compare18.log`：`identical_files=299 different=0 extra=0`；`kernels_with_R27=0` |
| HVX 重新生成并比较（三个 kernel、`--entry`、`--preprocessed`） | `hvx/regen18.sh` | s8 0；s8 `--entry` 0；f32 0；qs8 0；`--preprocessed` 1（与 v1.7 相同的预期拒绝） | `logs/hvx-regen18.log`：五个目录全部 `different=0`；输出 `hvx/final18/` |
| x86 目标 kernel | `x86/run_x86.sh rvv_ptr_lower-v18 x86/out18` | 5 个 kernel 全部 0 | `logs/x86-run.log`：确定性 10/10 文件一致、0 NONDET；幂等性 5/5 `rewrites=0` |
| x86 宿主差分 | `x86/diff/run.sh` | 0 | `logs/x86-diff.log`：15 组（5 kernel × -O0/-O2/-O3），velu 每组 140 000 次、vsigmoid 每组 28 000 次，`mismatches=0` |
| x86 差分负控 | `x86/diff/negctl.sh` | 驱动 rc=1（预期） | `logs/x86-negctl.log`：把 sigmoid-u8 改写输出里的系数 `0x1.FFFDC6p-2f` 改成 `…C7…`，3446/28000 不一致 |
| v1.5 的 x86 验证（vabs、vlrelu） | `x86/validate18.sh` | 0 | `logs/x86-validate18.log`：确定性、幂等性、token 不变（vabs）、差分全部通过 |
| 条件变体（18 个） | `regress/mutants18.sh`；其中两个定义修正后用 `regress/mutants18b.sh` 重跑 | 0 | `logs/mutants18.log`（完整一轮：16 BITES、2 NO-BITE）、`logs/mutants18b.log`（重跑那两个：2 BITES）；见"重试" |

x86 差分驱动 `x86/diff/drv.c`：随机输入含带随机 payload 的 NaN（正负）、±inf、±0、非规格化数、整数/二进制小数、较大幅度随机值；元素数 1..70（覆盖所有尾部长度和各展开因子）；输出缓冲区带哨兵值，整块 384 字节按比特比较；velu 用 5 组 `(prescale, alpha, beta)` 参数；编译选项 `gcc -mavx2 -mfma -ffp-contract=off -std=gnu11`。原版编进一个对象，改写版编进另一个（用 `-D` 换符号名），同一个驱动调用两者。这是测试证据，不是证明。

## R27 每项条件：实现与测试

实现在 `rvv_ptr_lower.py`：`ASM_HEAD`、`R27_PURE_*`、`empty_asm_shape`、`r27_pure_operand`（`_cond_side_effect` 之前）和 `normalize()` 内的 `r27`（`visit` 在旧 R14 路径之前先调用它，`r27` 返回 False 时才走 R14 或 ASM 拒绝）。因为 clang 的 `GCCAsmStmt` JSON 不含模板、操作数角色、clobber 和 volatile 信息（子节点只有操作数表达式，输出与输入混在一起），语句形态在拼写文本上检查，操作数在 AST 上检查。

| 条件 | 实现 | 正例 | 反例夹具（规则 / 实际拒绝原因已逐个核对 `show.py`） | 条件变体 |
|---|---|---|---|---|
| 空模板 | `empty_asm_shape`：第一段恰为 `""` | 全部正例 | 01 非空模板（ASM）；19 宏里非空模板（MACRO，与 v1.7 相同） | 抓到 01、19 |
| 无输出操作数 | 第二段为空 | 同上 | 02 `"=m"(b)`（ASM） | 抓到 02 |
| 无 clobber | 恰好三段（`len(parts) == 3`） | 同上 | 03 `: "memory"`（ASM） | 抓到 03 |
| 无 goto 标号 | 同上；另有两层冗余：`ASM_HEAD` 不认 `goto`，标号操作数不在纯度白名单 | 同上 | 04 `asm goto(... :: lbl)`（ASM） | 三层同时关掉才抓到 04（见"重试"） |
| 只有输入且非空 | 第三段非空 | 同上 | 05 `asm volatile("")`（只有一段，ASM）；05b `asm volatile("" ::)`（输入为空，ASM） | 抓到 05b |
| 语句内无注释 | 文本含 `/*` 或 `//` 即拒绝（保守） | 同上 | 11（ASM） | 抓到 11 |
| 操作数无副作用 | `r27_pure_operand` 白名单：变量引用、隐式转换、括号、字面量、成员、下标、C 风格转换；一元 `& - + ~ !`；二元算术/位/比较/逻辑。`*` 解引用、调用、赋值、自增减都不在白名单 | f7：`s.b[1]`、`arr[n & 3]`；f4：`(x) + 1` | 06 `b++`；07 `h()`；08 `b = 3`（ASM，消息为 R27 操作数条件）；18 宏里的 `b++`（ASM） | 一元/二元/节点种类三个变体分别抓到 06/08/07；独立站点和宏路径的纯度检查分别抓到 06–10、18 |
| 操作数无 volatile 访问 | 子表达式类型含 `volatile` 即拒绝 | — | 09 `"m"(vg)`；10 `"r"(vg)`（ASM） | 抓到 09、10 |
| 宏：函数式宏，`#define` 行只有 `#define NAME(params) <asm>[;]` | `ftext` 里按拼写位置读出逻辑行（处理反斜杠续行），`prefix`/`suffix` 全匹配正则 | FORCE（带 `;`）、FORCE_NOSEMI、FORCE_CONT（续行）、FORCE_MULTI（多个操作数）、`FORCE (b)`（空格） | 12 宏体先有别的语句；13 宏体后有别的语句；16 对象式宏；17 两个宏拼成一条语句（MACRO） | 抓到 12、13 |
| 宏：被调用的宏就是定义这条 asm 的宏 | `mi.group(1) == mdef.group(1)` | — | 14 外层宏 `OUTER(x) FORCE(x) (x)++;`（MACRO） | 抓到 14 |
| 宏：首尾 token 来自同一次调用 | `ob == oe` | — | 17 | 抓到 17 |
| 宏：只替换这一次调用，保留宏体自带的 `;` | `low.edit(ob, close+1, 注释 [+ ";"])` | f2 `FORCE(b) return …`（无用户 `;`）；f9 `if (…) FORCE(b) else …`（宏的 `;` 是 if 体的结束） | 15 宏调用在另一个宏的实参里（MACRO，由 `macro_body` 返回 None 拦截） | 去掉保留的 `;` 抓到 f9 |
| 独立语句保留 `;` | 替换为 `/* R27: empty asm removed */;` | f8 四种拼写；f10 `if (…) asm volatile(…); else …` | — | 去掉 `;` 抓到 f10 |
| 对齐专用 asm 仍走 R14 | `empty_asm_shape` 要求模板为空，所以 `.balign` 不会进 R27 | R14+R27 混合夹具：R14 事件 1、R27 事件 1 | — | 此处没有独立变体（见下） |
| 宏在使用点之后被重定义 | 按拼写位置读 `#define`，不依赖 `-dM` 表 | `#undef`/重定义夹具：只有使用点处的旧定义生效，R27 事件 1，执行结果与原版相同 | — | — |
| 其他 ISA / 预处理单元 | 与 ISA 无关 | neon、hvx 各 2 个事件；`--preprocessed` 单元里的独立语句 | — | — |

- 所有正例都用宿主 gcc 编译原版和改写版，要求 stdout 和返回码相同（`exec_equal`）；再对输出重跑一遍检查幂等；hvx 例不做幂等（与既有 hvx 夹具一致）。
- R27 的 26 个夹具名都以 `R27 ` 开头，`--only R27` 单独运行。

### 对 v1.7 的回归

`compare18.py` 对 RVV 35、NEON 40 个 kernel 的 299 个输出文件逐字节比较（版本串 1.7.0→1.8.0 归一化，JSON 去掉 `tool` 字段）：全部相同，没有任何文件新增或缺失。这 75 个 kernel 里没有 R27 事件，因此"除含 R27 事件的 kernel 外逐字节相同"在这里的含义是"全部相同"。HVX 的五个输出目录同样全部相同。

### 目标 kernel 的 R27 事件与 x86 输出

| kernel | R27 事件（源里 `XNN_FORCE_REALIZATION(` 出现次数） | 其他规则事件 | 拒绝 |
|---|---|---|---|
| f32-velu-avx2-rr1-lut4-p4-perm-u32 | 7（7） | R17 ×2、R18 ×1、R21 ×38 | 无 |
| f32-vsigmoid-avx2-rr1-p5-div-u8/16/24/32 | 11（11）每个 | R17 ×1、R21 ×2 每个 | 无 |

R27 的数量与源文件里的宏调用次数一致；对 sigmoid-u8 的原版和输出做 `diff`，只有三类变化：`static const int32_t mask_table` 去掉 `static`（R17）、11 行 `XNN_FORCE_REALIZATION(x);` 变成 `/* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;`（R27，第二个 `;` 是用户写在调用后的）、`_mm_movehl_ps(vf_lo, vf_lo)` 加临时变量（R21）。

## 重试与修正（都发生在最终文件之前或只涉及测试脚手架）

1. **三个正例夹具第一次失败**：工具日志里 R27 事件数正确、无拒绝，失败来自夹具的检查函数 `no_asm_outside_defines`：它把我写在替换注释里的词 "asm"（`/* R27: empty asm removed … */`）和宏续行里的 `__asm__` 当成残留的 asm。修正夹具检查（先去掉注释、合并续行再找 asm 语句），没有改工具。
2. **R14 混合夹具**第一次用 `__asm volatile(".balign 16")`：v1.7 的 `ASM_ALIGN` 只认 `asm`、`__asm__`，不认 `__asm`，所以被 ASM 拒绝。这是 v1.7 既有行为，R27 不改它；夹具改用 `__asm__ volatile(".balign 16")`。
3. **第一轮条件变体 3 个 NO-BITE，逐个处理**：
   - "无 clobber 且无 goto"原本合并成一个变体并期望抓到 03 和 04：只抓到 03，因为 04（`asm goto`）还有两层冗余防线（`ASM_HEAD` 不匹配 `goto`；标号操作数不在纯度白名单）。拆成"无 clobber"变体（抓 03）和"无 goto"变体（同时关掉三层，抓 04，重跑后抓到）。
   - "宏的 `#define` 前缀"变体的正则写错（把 `.*` 放在前面，没有放在结尾）所以没有生效：改成 `…\)\s*.*`，重跑后抓到 12——这一项在 `final18.sh` 的完整一轮里已经是 BITES。
   - "对齐 asm 仍为 R14"变体 NO-BITE：我在 `r27` 里写的 `ASM_ALIGN.match(stmt) or` 是死代码（`empty_asm_shape` 要求模板为 `""`，`.balign` 本来进不来）。**删除了这段死代码**（工具文件只因此改动一行），之后才开始 `final18.sh`，所以最终 sha256 上完整跑过全部检查。
   - 同时有两个后台任务写同一个 `regress/mutants18/` 目录（我误启动了两次），第一次的结果被覆盖、出现 "can't open file" 噪声；之后只认 `final18.sh` 里完整重跑的那一轮。
4. **完整一轮之后的 2 个 NO-BITE（`logs/mutants18.log`）**：
   - "无 goto"变体（见上，已通过 `mutants18b.sh` 重跑抓到）。
   - "调用的宏就是定义 asm 的宏"变体：期望抓到 14 和 15，只抓到 14。15（`WRAP(FORCE(b))`）另有一层防线：宏实参里的 token 在 `macro_body` 里返回 None，直接跳过宏路径。把期望改成只有 14，重跑后抓到。15 的拒绝由 `macro_body` 保证，没有独立变体。
   - 这两个变体只改了 `regress/mutants18.py`（以及新增名称过滤参数），没有改工具；完整 18 个变体里 16 个来自完整一轮（`logs/mutants18.log`）、2 个来自重跑（`logs/mutants18b.log`），**没有把 18 个在一次运行里再跑一遍**。

## 监督者决策项

1. **零操作数形式 `asm("")` / `asm volatile("")` 拒绝。** 批准范围写的是"只有输入操作数"，所以这里按字面保守处理（夹具 05、05b）。XNNPACK 里没有这种用法；若要接受，把第三段非空条件放宽即可，语义依据相同（空模板、无输出、无 clobber）。
2. **只处理函数式宏。** `#define FORCE(x) asm(...)`；对象式宏（夹具 16）、两个宏拼成一条语句（17）、外层宏包着内层宏（14）、宏调用出现在另一个宏的实参里（15）仍按 v1.7 报 MACRO。XNNPACK 的 `XNN_FORCE_REALIZATION` 满足条件。
3. **操作数纯度用 AST 白名单**，不含 `*` 解引用和任何调用。`XNN_FORCE_REALIZATION(*p)` 之类会被拒绝（ASM）。解引用读内存没有副作用，但可能陷入未定义行为，保守起见不放行；需要时可以把 `*` 加进一元白名单。
4. **宏的判定以使用点的拼写位置为准**（读那一行 `#define`），不是以调用后的最终宏表为准；所以使用点之后的 `#undef`/重定义不影响判定（夹具 R27_REDEF）。
5. **`__asm` 拼写只被 R27 接受**，R14（对齐指令）仍只认 `asm`/`__asm__`，沿用 v1.7 行为。若希望 R14 也认 `__asm`，需要改 `ASM_ALIGN`；这不在本轮范围。
6. **语句内有注释一律拒绝**（保守）。
7. **RVV/NEON 回归没有 R27 事件**，所以回归比较不能说明 R27 在这些 kernel 上的行为；R27 在真实 kernel 上的证据来自 x86 的 5 个 kernel 和夹具。XNNPACK 里使用 `XNN_FORCE_REALIZATION` 的 `.c` 文件共 3563 个，我只跑了要求的目标；其他文件可能因别的规则（R21 等）拒绝，与 R27 无关。
8. R27 删除的是 asm 语句本身，**不证明编译器生成的代码在删除前后相同**（`XNN_FORCE_REALIZATION` 的用途就是阻止编译器把常量折叠掉）。这只影响生成代码，不影响 C 抽象机语义，也不影响 `-O0`/`-O2`/`-O3` 下的差分结果；但如果以后有人要比较机器码，需要知道这一点。

## 发现的问题与下一步

- 工具层面未发现新缺陷。R14 的 `ASM_ALIGN` 不认 `__asm` 是 v1.7 起的既有限制（见决策项 5）。
- 建议合入后：把 `rvv_ptr_lower-v18/` 的三个改动文件（`rvv_ptr_lower.py`、`rule_tests.py`、`README.zh-CN.md`）合入仓库 `tools/rvv_ptr_lower/`，`config.json` 不变。
- 下一步等监督者对上面各项的意见；F1–F3 仍按上一轮结论等待 W02 的结果。

---

# 第 4 轮：rvv_ptr_lower v1.7（`--isa hvx`、R25 `--entry`、R26 lane-0 读）

## v1.7 结论

**完成，有若干项需要监督者决定（见"监督者决策项"）。** `--isa hvx` 已实现，R25、R26 已实现并通过全部检查：规则夹具 73/73；16 个"只关掉一个条件"的测试用变体全部被夹具抓住（0 个 NO-BITE）；35 RVV + 40 NEON 对 v1.6 的回归 **299 个文件逐字节相同、0 差异**；W03 的 `s8-rmax-hvx-u256-acc2.c` 用 v1.7 改写后 rc=0、14 条改写、0 拒绝，qemu-hexagon（`-cpu v67`）原版 vs 改写版差分 4200 例 0 不一致；另两个 HVX kernel：`qs8-vaddc-minmax-hvx-u32` 差分 3600 例 0 不一致，`f32-vadd-hvx-u32` 无法执行（后端不能选 `vconv.sf.qf32`，两个 QEMU 都没有实现），只能做 LLVM IR 发射检查（原版和改写版都 0 错误）。**重要的限制：** XNNPACK 头文件里的 `xnn_*` wrapper（含带 R26 lane-0 读的 `xnn_reduce_max_s8`、带 `*(uint8_t*)&v` 的 `xnn_set1_s8`）本工具不降低函数体（F1–F3 按任务书暂缓），改写后的 kernel 把 wrapper 当作操作；wrapper 要么进合同库（平凡转发才行，这几个都不是），要么等 F1–F3。H7 未实现（XNN-004，V-007）。

## v1.7 工作位置与不变量

- 工作副本：`work/rvv_ptr_lower-v17/`（从 v1.6 复制）。与仓库 `tools/rvv_ptr_lower/` 的差异文件：`rvv_ptr_lower.py`、`config.json`（新增 `isa.hvx`）、`rule_tests.py`、`README.zh-CN.md`。仓库原件未动；没有 commit、push、切分支，没有手改 kernel 源码。
- 版本串 `rvv_ptr_lower 1.7.0`。sha256（最终文件，所有测试都在它上面最后运行过）：
  - `rvv_ptr_lower.py` `437940441ee5fb4c77d8ab064c321948905427bd8183f35c71758d7aef4785d6`
  - `config.json` `9c2c2a260436fbba87914f1b59e2ba538bc1c6737a02f8d8914815424025e102`
  - `rule_tests.py` `66452daf8a6429cafa1a4dbdd8c7786de4df5c8b16aed9e2f79537255038fd87`
  - `README.zh-CN.md` `757dd95d547bd00015403a24475346976b2d4384b0bad0c0f49cba7859c39cd1`
- 三个 HVX kernel 的原文 sha256（`benchmark/XNNPACK` 固定版本，未改）：
  - `s8-rmax-hvx-u256-acc2.c` `5c5b57b8528f3fad9ab10a490c3ea8e719b50cdd0e88daea90029ad489508174`（改写输出 `0dfe00885adb5618f8492ba8dfd1b27625a784150d0b9b3ad79d29e8dee75851`）
  - `qs8-vaddc-minmax-hvx-u32.c` `60af60259a9df1187a1646f91482308a288986015257b79e95d29a56fcd98396`（改写输出 `21f983fa0b818fcbcdd8c2813a7e3ee2a3ed5d836da1f8e7fad53d22f527ba4f`）
  - `f32-vadd-hvx-u32.c`：未单列哈希；输出与原文在 `hvx/o17-f32/` 中。

## v1.7 命令、退出码、日志

工作目录 `work/`，Zig 缓存 `work/zigcache`。最终验证由 `regress/final17.sh` 一次性执行（日志 `logs/final17.log`，rc=0），在最后一次修改 `rvv_ptr_lower.py`（只改模块文档字符串）之后运行。

| 步骤 | 命令 | rc | 日志 / 输出 |
|---|---|---|---|
| 规则夹具（73 例） | `regress/rule_tests17.sh` | 0 | `logs/rule-tests-v17.log`：`73/73 cases as expected` |
| 回归（35 RVV + 40 NEON）+ 比较（对 `regress/out-v16`） | `regress/go.sh rvv_ptr_lower-v17 regress/out-v17 logs/regress-v17.log`；`python3 regress/compare17.py regress/out-v16 regress/out-v17` | 0 | `logs/regress-v17.log`；比较：`identical_files=299 different=0 extra=0` |
| 条件变体（16 个） | `regress/mutants17.sh` | 0 | `logs/mutants17.log`（16 BITES，0 NO-BITE），`regress/mutants17/mutants.json` |
| HVX 重新生成（三个 kernel + `--entry` + `--preprocessed`） | `hvx/regen.sh` | s8 0；s8 `--entry` 0；f32 0；qs8 0；`--preprocessed` 1（预期拒绝） | `logs/hvx-regen.log`；与前一次输出比较 `DIFF`=0 |
| qemu-hexagon 差分 + f32 IR | `hvx/diff/run.sh` | s8 0；qs8 0；f32 执行 1（见下）；IR 0 错误 | `logs/hvx-diff.log`；输出目录 `hvx/o17a`、`hvx/o17-qs8`、`hvx/o17-f32`、`hvx/o17a-entry`、`hvx/o17pp` |
| 与 W03 草稿逐条比较 | `python3 scratch/cmp_w03.py` | 0 | 结果见下节 |

`go.sh` 的比较归一化了版本串 1.6.0→1.7.0 和 json 的 `tool` 字段。RVV/NEON 回归不带 `--entry`，R25 不运行；R26 只在 hvx 下运行，所以 299 个文件无任何变化。

## 新规则每项条件：实现与测试

R25、R26 的实现在 `rvv_ptr_lower.py`：`r25`（约第 2188 行）、`_non_call_refs`/`fn_refs`（与 R20 共用）、`pun_info`（约第 630 行）、`prescan`（约第 660 行）、`pun_text`（约第 693 行）、`load_info`、`call_site`、`gen_header`。`lower_file` 的阶段顺序：R12（仅 rvv）、R20（仅 `--preprocessed`）、**R25（仅 `--entry`）**、R23、normalize（R14–R19）、R21（`enable_r21`）、R22（hvx 跳过）；每步后重新解析。

| 条件（不满足则保留或拒绝） | 夹具（`rule_tests.py`） | 条件变体是否抓住 |
|---|---|---|
| R25：入口自身保留；入口未定义则拒绝 | R25 entry-missing rejection | 是（`the entry must be defined`，1 个夹具失败） |
| R25：不在调用图内的函数删除，含原型 | R25 positive；dead-helper | 是（`unreachable functions are deleted` 5；`prototypes are deleted with the definition` 2） |
| R25：被调函数（直接、传递）保留 | R25 positive；cycle；address-taken fixture 的 `leaf`/`leaf2` 深度 3 链 | 是（`direct callee` 3；`transitive closure` 3） |
| R25：取地址或在调用之外被引用的函数保留（含来自死函数、非函数顶层声明） | address-taken 负控、top-level decl | 是（`address-taken` 2；`non-function top-level declarations` 1） |
| R25：带属性的函数保留（constructor、destructor、used、retain、weak、weakref、alias、ifunc、asm 标签） | attribute 负控 | 是（`attribute-pinned` 1） |
| R25：`alias`/`cleanup` 属性指名的函数保留 | `alias`；`clean_dead`/`dead_user`（cleanup 指名函数，且宿主函数本身被删） | 是（`alias` 1；`cleanup` 1） |
| R25：没有 `--entry` 则不运行 | off-without-`--entry`；hvx no-entry VECPARAM 负控 | （夹具直接断言） |
| R26：`v` 是局部、非静态 | 全局向量负例、静态负例 | 是（`local-variable check` 1） |
| R26：非 volatile | volatile 负例 | 是（1） |
| R26：`T` 只能是字符类或元素类型 | 16 个负例中的类型负例（`int32_t` 在长元素向量上、`signed char` 拼写等） | 是（3） |
| R26：只作右值读取（写、复合赋值、自增、对结果取址拒绝） | 4 个负例 | 是（4） |
| R26：其余对向量变量的取址一律拒绝（ADDROF） | 数组形式、经中间指针变量、普通 `&v` 传给函数 | 是（10 个夹具失败） |
| R26：操作数必须是向量变量 | 标量上的 `*(char*)&x` 不处理 | 是（1） |

R26 正例：char 类、元素类型、pair、const 的 lane-0 读；`qcp_p_lane0_<类>_<拼写>(&v)` 在 `qcp_hvx_ptr_ops.h` 里是对 `v` 首字节的 `memcpy` 读取，宿主编译后的夹具输出与原版相同。"变体"指由 `regress/mutants17.py` 生成的、只关闭一个条件的测试用工具副本（只用于测试，不产出任何输出）；要求对应夹具必须变为失败。

**重试记录：** 变体测试第一次运行 14 个抓住、2 个没抓住（`cleanup` 属性、传递闭包）。我没有放松检查，而是加强夹具：地址取走夹具里加 `leaf2` 深度 3 链；属性夹具里加 `clean_dead` 和宿主为死函数的 `dead_user`。重跑后 16/16 抓住。之前的一次中间失败是 `rvv_ptr_lower.py` 里一个转义错误（`\!=`）的语法错误，当场修好，回归随后 299 个文件相同。规则夹具在开发过程中因几处期望写错（R20 抢先于 R25；VECPARAM/STATIC/VECEXPR 的拒绝名；`signed char` 的拼写）失败，都是改夹具的期望，没有改工具。

## HVX：三个 kernel 的结果

| kernel | rc | 改写数 / 规则计数 | 拒绝 | 差分 |
|---|---|---|---|---|
| `s8-rmax-hvx-u256-acc2` | 0 | 14：R23 2、R15 2、R1 4、R2 1、R4 4、R6/R8 1 | 0 | qemu-hexagon v67：4200 例 0 不一致（`logs/hvx-diff.log`） |
| `qs8-vaddc-minmax-hvx-u32` | 0 | 29：R1 17、R2 2、R3 2、R4 6、R6/R8 2 | 0 | qemu-hexagon v67：3600 例 0 不一致 |
| `f32-vadd-hvx-u32` | 0 | 8：R1 6、R6/R8 2 | 0 | **不能执行**：见下 |

- 差分驱动 `hvx/diff/drv.c`：把原 kernel 与改写后的 kernel 用 `-D<入口>=orig_k/low_k` 改名编进同一可执行文件，输入相同，`memcmp` 输出区。s8-rmax 覆盖 batch 1..700、6 组随机数据（含 −128 的初始值）；qs8 覆盖 12 组参数 × n 1..300，含 `output_min/max` 取边界；f32 的输入含 NaN 负载、−inf。编译选项 `-mcpu=hexagonv67+hvxv68+hvx_length128b`，运行 `qemu-hexagon-static -cpu v67`。`pthreadpool.h` 缺失，使用 `stub-include`（与 x86 配置相同做法）。
- **f32-vadd 不能执行：** 后端报 `Cannot select: intrinsic %llvm.hexagon.V6.vconv.sf.qf32.128B`（v67 目标选不出该指令）。两个 QEMU（7.2 与 11.1.3）都没有实现 HVX qf32/IEEE sf 指令，因此不能做差分。我只做了前端检查：`-S -emit-llvm` 分别对原版和改写版，错误数都为 0（`logs/hvx-diff.log` 末两行）。所以 f32 的改写正确性只有规则论证和 IR 级发射检查，没有执行证据。如果监督者需要，可以请他人用支持 qf32 的真机或模拟器补测。
- `hvx/o17a-entry`：对 s8-rmax 加 `--entry xnn_s8_rmax_ukernel__hvx_u256_acc2`，输出与不带 `--entry` 的逐字节相同（R25 没有可删的函数，`r25_retained` 只有入口）。
- 确定性：规则夹具里对 hvx 输出做了两次运行比较；`hvx/regen.sh` 重新生成的输出与前一次逐字节相同。

### `--preprocessed` + hvx

对 `hvx/s8-rmax.pp.c`（由 `scratch/mkpp.py` 用 clang 预处理 s8-rmax 得到的自包含单元）：解析成功，R25 运行；工具 rc=1，5 条拒绝：`xnn_max_s8` 和 `xnn_reduce_max_s8` 的 VECPARAM，`xnn_loadu_s8`、`xnn_set1_s8` 的 VECRET，一处 VECEXPR（CallExpr 初始化）。原因是预处理后 wrapper 的函数体进入了被降低的文件，而按任务书 F1–F3 暂缓。这与"wrapper 当作操作"的路径是互斥的两条路径，目前只有前者能产出结果。

## 与 W03 草稿工具输出的逐条比较

W03 的输出 `.../w03-hvx-probe/work/s8-rmax-hvx-v2/proof/lowered/s8-rmax-hvx-u256-acc2.lowering.json`：37 条改写（F1 9、F2 3、F3 1、H7 2、P1 1、P2 1、P4 3、R1 4、R2 1、R4 11、R8 1）。v1.7：14 条。差异（`scratch/cmp_w03.py`）：

| # | W03 | v1.7 | 原因 |
|---|---|---|---|
| 1 | F1/F2/F3：把 `xnn_max_s8`、`xnn_reduce_max_s8`、`xnn_loadu_s8`、`xnn_set1_s8` 的头文件函数体内联、改成指针形式 | wrapper 当作操作：`qcp_p_xnn_max_s8` 等，函数体不动 | 任务书规定 F1–F3 暂缓。后果：wrapper 的函数体不在被证程序里，需要按平凡转发 wrapper 入合同库，或等 F1–F3 |
| 2 | `qcp_p_vmemu_int8_t` 作 load | `qcp_p_load_HVX_UVector_int8_t`（只在函数体里出现，主文件里是 `qcp_p_xnn_loadu_s8`） | 命名按 `ptr_ops` 的新规则 |
| 3 | P4：`do { … } while (--batch != 0)` 变成 `while (batch != 0)` 并把 `batch -= 1` 放循环体 | R15：保持 do-while，`batch -= 1` 移入循环体 | v1.7 保留 do-while 形态（R15 已存在）；P4 未实现。注意：R15 输出里的 do-while 在 QCP 2.1.4 上的行为需要 E3 端确认；若崩溃，按用户 11-07 的"人工审核的兼容改写"流程处理 |
| 4 | P2：`*input++` 拆分 | R23（相同语义，同样 2 条记录：`input++`→`input` 加 ` input += 1;`） | 同一改写，规则名不同 |
| 5 | P1：`*(uint8_t*)&v` → `(uint8_t)v`（`xnn_set1_s8` 体内，标量） | 不动（在头文件函数体内；标量 pun 不是向量 lane 读，R26 不碰） | 依赖 F1–F3 |
| 6 | H7：`float xnn_reduce_max_s8` 返回改 `int`，`*(uint8_t*)&v` → `qcp_p_lane0_uint8_t(&v)` | 不实现 H7；`qcp_p_xnn_reduce_max_s8` 保留 `float` 返回（XNN-004，fix V-007） | 任务书：H7 不实现。R26 在 wrapper 体内才会触发，所以主文件里不出现 R26 事件，只由夹具覆盖 |
| 7 | R4 11、R1 4、R2 1、R8 1 | R4 4、R1 4、R2 1、R6/R8 1 | 差额 7 条 R4 在 W03 里属于 `xnn_reduce_max_s8` 体内的 7 级旋转最大值，v1.7 不降低 wrapper 体 |
| 8 | 临时变量命名 `qcpv_tN` 从 15 起（头文件体内先用掉 14 个） | 从 1 起 | 同上 |

主文件内的改写（R1 4、R2 1、R4 4 加 R8 1，共 10 条）与 W03 的对应条目一一相同，只是 wrapper 调用名加了 `qcp_p_` 前缀。

## 监督者决策项

1. **wrapper 作操作而不内联。** v1.7 把 `xnn_*` 头文件 wrapper 当作操作处理，函数体不降低。`xnn_max_s8`、`xnn_loadu_s8` 看起来是平凡转发，但 `xnn_loadu_s8` 是 `*((HVX_UVector*)ptr)`（不是 `return INTRIN(形参);`），`xnn_set1_s8` 有 `*(uint8_t*)&v` 和类型转换，`xnn_reduce_max_s8` 是 7 级组合，都**不满足**"平凡转发"的机械条件。所以这些 wrapper 需要证明函数体，而函数体里有向量按值参数/返回，需要 F1–F3 才能进 QCP。请监督者决定下一轮是否做 F1–F3。
2. **R26 的范围。** 只接受局部自动存储、非 volatile 的向量变量；`T` 只能是字符类或元素类型（含无符号变体）；偏移 0；右值读取。`signed char`（拼写含空格）和长元素向量上的 `int32_t` 拒绝；用 `int8_t`、`uint8_t` 等 typedef 拼写可用。是否需要放宽空格拼写，请定。除 R26 站点外，对向量变量的 `&v` 一律拒绝（ADDROF）。lane0 操作名带向量类：`qcp_p_lane0_<类>_<拼写>`，与 W03 的 `qcp_p_lane0_uint8_t` 不同。
3. **Q6 宏范围。** 只接受 `Q6_X(P..) → __builtin_HEXAGON_V6_name_128B(P..)` 的平凡转发宏（用 `clang -E -dM` 检查）；其他宏拒绝。
4. **解析标志。** 直接调 clang `-target hexagon-linux-musl -mcpu=hexagonv67 -mhvx=v68 -mhvx-length=128B`，与 W03 的 `zig cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv68+hvx_length128b` 等价（任务书指定的参数）。`ledger.json` 里要写 `__HVX_ARCH__`（=68）与向量长度 128 B；这与"QEMU 7.2 只支持 v67"并存：差分用 `hexagonv67+hvxv68` 编译，在 `-cpu v67` 上运行（s8-rmax、qs8 都能运行）。
5. **向量类规范化。** int 元素和 long 元素向量统一映射到 `HVX_Vector`/`HVX_VectorPair`（`vector_canonical`）。R22 对 hvx 不运行，R21 对 hvx 关闭。
6. **R25 的保守性。** 没有 `--entry` 时不运行；"死函数里的取地址"保守保留（可能多留，不会多删）；头文件里的函数不动。QCP 对不被调用的、带按值向量形参的函数会失败，所以 R25 对 XNNPACK 生成文件很有用，但调用者必须传入真正的入口名。
7. **f32-vadd-hvx 没有执行证据**（见上），只有 IR 发射检查。

## 发现的问题与下一步

- `zig cc -fsyntax-only` 在本环境报 FileNotFound，改用 `-S -emit-llvm`；`/tmp/claude` 不可写，临时文件在 `work/scratch`。这些是环境问题，不是工具问题。
- XNNPACK `f32-hvx.h` 在 298 行重复定义 `XNN_SIMD_NUM_RCP_ITER_F32`（编译告警 `-Wmacro-redefined`，原版与改写版相同），不是本工具引入的。
- 下一步建议：F1–F3（内联 wrapper 体，同时解决 `xnn_reduce_max_s8` 的 R26 和 `xnn_set1_s8` 的标量 pun），或把需要的 wrapper 作为合同库项逐个审阅；P4 若 QCP 在 R15 输出的 do-while 上崩溃再走人工兼容改写；H7（V-007）与 XNN-004 一起决策。


---

# 第 3 轮：rvv_ptr_lower v1.6（只加 R23：`*p++` 拆分）

## v1.6 结论

**完成，但有一项需要监督者决定：R23 的严格拒绝使 4 个 kernel 从"原样通过"变成"被拒绝"。** R23 已实现并通过：目标 `s8-rmax-neon-u32-acc2.c` 用 `--isa neon` 改写后 `*input++` 消失（`const int8_t vt = *input; input += 1;`），qemu-aarch64 差分 7200 例 0 不一致，负控（去掉 `input += 1;`）被抓住（518/7200 不一致，rc=1）；规则夹具 45/45；10 个"只关掉一个条件"的测试用变体全部被夹具抓住；35 RVV + 40 NEON 对 v1.5 的回归中，**284 个文件逐字节相同，6 个 kernel 有差异，且每一个都有 R23 事件，没有任何意外差异**。回归的代价：RVV `f32-gemm-minmax`、`f32-igemm-minmax`，NEON `f32-maxpool`、`f32-argmaxpool` 被 R23 拒绝（v1.5 下 rc=0 原样通过）。是接受这 4 个拒绝，还是批准扩展规则（见"监督者决策项"），请监督者定。

## v1.6 工作位置与不变量

- 工作副本：`work/rvv_ptr_lower-v16/`（从仓库 `tools/rvv_ptr_lower/` v1.5 复制）。与仓库 v1.5 的差异文件只有 `rvv_ptr_lower.py`、`rule_tests.py`、`validate_neon.py`、`README.zh-CN.md` 修改和 `validate_r23_target.py` 新增（`config.json`、`validate.py`、`validate_x86.py`、`stub-include/` 未变）。仓库原件未动。
- 版本串 `rvv_ptr_lower 1.6.0`。sha256：
  - `rvv_ptr_lower.py` `7b9f073c7b75a1a3fd6c533c762daf72430b419f8bcc0f32c7e039611a022d8e`
  - `config.json` `6f5c0d06fab424c8506614c651220871183420a7d77c734997ea63cfa5c88a37`（与 v1.5 相同；R23 对所有 ISA 开启，不设开关）
  - `rule_tests.py` `bde0c598831c59404dfae308fc4cca0ed1ec3af23ef7e43628640e4648423c76`
  - `validate_r23_target.py` `83de129600cbbb18eeacfb8fa9a51ef9a23095d0a709d3a34c291862023fbfb8`
  - `validate_neon.py` `c9608495d76d9624aea7a6492ed6eba4ae4f0883c8594c8b24606cef1e0abc33`
- 目标源文件 `benchmark/XNNPACK/src/s8-rminmax/gen/s8-rmax-neon-u32-acc2.c` sha256 `97cda781db1f78eebd37ab03f8d50a07e639b4c8b5096a2f8e2ae73c1183d174`，未改。没有 commit、push、切分支，没有手改 kernel 源码，所有输出来自工具。

## v1.6 命令、退出码、日志

工作目录 `work/`，Zig 缓存 `work/zigcache`。

| 步骤 | 命令 | rc | 日志 / 输出 |
|---|---|---|---|
| 规则夹具（45 例） | `regress/rule_tests16.sh`（由 `regress/final16b.sh` 调用，最后一次运行） | 0 | `logs/rule-tests-v16.log`：`45/45 cases as expected` |
| 回归 + 比较（先删 `regress/out-v16`） | `regress/regress16.sh`（由 `regress/final16.sh` 调用） | 0 | `logs/regress-v16.log`，`logs/compare-v16.txt` |
| 目标 kernel 差分 + 负控 | `regress/validate_target16.sh` | 0 / 1（负控预期 1） | `logs/validate-target16.log`、`logs/validate-target16-negctl.log`，`regress/validate-target16/` |
| RVV QEMU 差分（VLEN 128/256/512，35 个 kernel） | `regress/validate16.sh` | 1（见下，2 个被 R23 拒绝） | `logs/validate-rvv-v16.log`，`regress/validate-rvv-v16/validation.json` |
| NEON QEMU 差分 | 同上 | 1（见下，非工具问题 + 拒绝） | `logs/validate-neon-v16.log`，`regress/validate-neon-v16/validation-neon.json` |
| 两个 QEMU 偶发崩溃 kernel 的单独重跑 | `regress/retry16.sh` | 0 | `logs/validate-rvv-v16-retry.log`（首次运行的备份：`logs/validate-rvv-v16-run1-flake.log`、`logs/validate-rvv-v16-run1-validation.json`） |
| R23 条件变体（10 个） | `regress/mutants16.sh` | 0 | `logs/mutants16.log`，`regress/mutants16/mutants.json` |

`regress/final16.sh` 顺序执行回归、目标、全量差分（每步先删旧输出）；`regress/final16b.sh` 执行规则夹具和变体。这两个脚本的运行都在最后一次修改 `rvv_ptr_lower.py` 之后（该文件的最后一次修改只是模块文档字符串）；`rule_tests.py` 在 `final16.sh` 之后又加了 1 个夹具（44→45），夹具和变体因此在 `final16b.sh` 里重跑，而回归、差分没有重跑（工具逻辑没变，`rule_tests.py` 不参与回归）。

## R23 每项条件：实现位置与测试

实现在 `rvv_ptr_lower.py`：常量 `R23_SAFE_*`（约第 1364 行）、`_incdec_deref`（1369）、`r23`（1381）、其中 `handle`（1426）逐项检查；`lower_file` 里 R23 在 R20 之后、`normalize` 之前运行（约第 1693 行），改写后重新解析。

| 条件（不满足则 R23 拒绝） | 位置 | 夹具（`rule_tests.py`） | 条件变体是否抓住 |
|---|---|---|---|
| `p` 是局部变量或形参：非全局、非函数内 static/extern | `handle`：`decls.get` + `storageClass` | p is a global；p is a function-local static | 是（3 个夹具失败） |
| 非 volatile | `handle`：`"volatile" in …` | volatile pointer | 是 |
| 函数内从未 `&p` | `handle`：`d["id"] in addr` | address of p taken in the function | 是 |
| `p` 在语句里只出现一次（初始化式、右端、左端再出现都拒绝） | `count_refs(stmt, p) != 1` | p occurs again（初始化式 / 右端 / 左端，3 个） | 是（3 个） |
| 操作数是普通变量（成员表达式 `s.p++` 拒绝） | `var is None` | member expression operand | 是 |
| 语句里只有一处这样的解引用 | `len(ss) > 1` | two different pointers in one statement | 是 |
| 声明语句是单个带初始化式的非 static 声明符 | `len(vds) != 1 …` | declarator without site next to one with；several declarators | 是（第 10 个变体，见下注） |
| 语句形状只有 `T v = e;` 和 `x = e;` | `elif … opcode == "="` | compound assignment；bare expression statement；return statement；deref on the LHS | 是（compound assignment） |
| 从站点到语句根只有 `R23_SAFE_*` 里的节点（`?:`、`&&`、`||`、`,`、调用实参都拒绝） | `handle`：祖先链 `ok` | conditional operator arm；right operand of &&；call argument | 是（3 个） |
| 语句是复合语句的直接子语句；条件、for 初始化式、无花括号体、case 标号语句都拒绝，带花括号的嵌套体作为各自的复合语句处理 | `check_compound_parts` | in an if / while / do-while / for condition；in a for initialiser；unbraced if / for body；case label statement（8 个） | 是（8 个夹具失败） |
| 站点在宏展开内 | `low.span` 抛 MACRO，转成 R23 | macro | （不在变体里，夹具通过） |

正例（11 个函数，宿主 gcc 编译原版与改写版，stdout 和 rc 逐字节相同，且没有残留的"解引用+自增"）：`T v = *p++;`、`x = *p++;`、`*p--`、`*++p`、`*--p`、赋值右端的前置形式、循环体里的声明、与二元运算/类型转换/括号/双重指针组合；x86 配置与 neon 配置各跑一遍。

变体测试说明：`mutants16.py` 为每个条件生成一个只关闭该条件的测试用工具副本（只用于测试，不产出任何输出），要求该条件对应的夹具必须变为失败，证明夹具确实依赖这个条件。**第一次运行时"单处解引用"变体没有抓到 `several declarators`**：该夹具同时被"单个声明符"检查拒绝（双重防护，所以关掉一个仍被另一个拒绝）。我没有放松检查，而是把变体的期望改成各自独立的夹具：`len(ss) > 1` 只由 "two different pointers" 抓；新增夹具 `int x = *p++, y = 5;`（只有一个站点，只有单声明符检查能拒绝）和第 10 个变体"single declarator per declaration"。重跑后 10/10 抓住（`logs/mutants16.log` 最后一行 `exit=0`）。

## 回归：35 RVV + 40 NEON，对 v1.5（`logs/compare-v16.txt`）

- 284 个文件逐字节相同（版本串 1.5.0→1.6.0 和 json 的 `tool` 字段已归一化），6 个 kernel 有差异，**每一个都有 R23 事件，意外差异：无**。新增文件 2 个，都是被拒绝的 NEON kernel 多出的 `lowering.json`。
- **R23 触发（2 个 kernel，全部是合法改写）：**
  - NEON `x32-packw-gemm-goi`：第 72 行 `bias++` → `bias` + ` bias += 1;`；第 80 行 `w0++` → `w0` + ` w0 += 1;`（共 4 条日志）。
  - RVV `f32-argmaxpool`：第 57、68、77、91、107 行 `id++` → `id` + ` id += 1;`（共 10 条日志）。
- **R23 拒绝（4 个 kernel，rc 0→1，v1.5 下原样通过）：**
  - RVV `f32-gemm-minmax`：多声明符 `float av0 = *ak0++, av1 = *ak1++, …;` →"several `*p++`-like dereferences in one statement"。
  - RVV `f32-igemm-minmax`：`__riscv_vfmacc_vf_f32m4(vacc, *a0++, …)` →"nested in a CallExpr"。
  - NEON `f32-maxpool`、`f32-argmaxpool`：`1 < k ? *i++ : i0` →"nested in a ConditionalOperator"。
- NEON `f32-spmm-minmax`、`qd8-f32-qc8w-gemm-minmax` 在 v1.5 就已解析失败，不变。
- 其余 69 个文件的输出与 v1.5 逐字节相同，说明 R23 在没有 `*p++` 形式的 kernel 上不产生任何影响。

## QEMU 差分

- **目标 kernel**（`validate_r23_target.py`，原版与改写版各编成 aarch64 目标文件，同一 harness：batch 1–300、4 个输入偏移、6 轮，输出缓冲区前后有哨兵字节，并检查输入未被改动）：`cases=7200 mismatches=0`，rc=0；改写结果里 `*input++` 已不存在（`deref_incdec_left=false`），R23 日志 2 条。负控：把改写后的文件中的 ` input += 1;` 手工去掉（只用于测试，在 `regress/validate-target16-negctl/broken.c`），差分报告 518/7200 不一致，rc=1，符合预期。
- **RVV `validate.py`（35 个 kernel，VLEN 128/256/512）：** 首次最终运行 31 OK、2 REJECTED（`f32-gemm-minmax`、`f32-igemm-minmax`，即上述 R23 拒绝）、2 CHECK（`f32-dwconv-minmax` 的 VLEN 128、`qs8-vadd-minmax` 的 VLEN 256 下改写版输出为空，即 QEMU 段错误；这两个 kernel 没有 R23 事件，改写版文件与 v1.5 逐字节相同，其余两个 VLEN 输出一致）。**这是第 2 轮已记录的 QEMU 7.2 偶发崩溃**，单独重跑（`regress/retry16.sh`）两个都 OK、rc=0。**所以没有一次 33/33 的单次运行，两次运行合并才是 33 OK + 2 REJECTED**，我按实际写。R23 触发的 `f32-argmaxpool`、`x32-packw-gemm-goi`：determinism、idempotence、difftest 全 True，三个 VLEN 的输出与原版逐字节相同（`f32-argmaxpool` 230 字节 6 个 dump，`x32-packw-gemm-goi` 854 字节 4 个 dump，`regress/detail16.py` 输出）。
- **NEON `validate_neon.py`（`--normalized-dir regress/out-v16/neon`）：** `identical=33 different_or_error=2 no_harness=2 no_normalized=3`，rc=1。`x32-packw-gemm-goi`（R23 触发）两侧 stdout 的 sha256 相同（`b77a8393bd02…`），rc 0/0，4 个静态数组 dump 一致，原版 harness 输出 PASS。`different_or_error=2` 是上游 `qs8-rdsum`、`qu8-rdsum` 本身编译失败（`floor` 未声明，与第 2 轮相同，原版也失败）。`no_normalized=3` 是 `f32-argmaxpool`、`f32-maxpool`（R23 拒绝）和 `f32-spmm-minmax`（v1.5 就已失败）：我给 `validate_neon.py` 加了 `NO-NORMALIZED` 状态，因为被拒绝的 kernel 没有输出文件，不加会崩溃或被误记为通过。
- 差分是测试证据，不是证明；R23 的正确性论证依据是规则表里的 C11 6.5.2.4 论证。

## 监督者决策项

1. **4 个 kernel 被 R23 拒绝。** 它们以前原样通过工具（`*p++` 留在输出里），是否原本就无法进入 QCP 我没有验证；按任务要求，R23 对不满足条件的一律拒绝。三个选择：
   - (a) 接受拒绝（如果这 4 个 kernel 不在 E2/E3 范围内，或将另有处理）。
   - (b) 批准扩展规则 **R23b**，草案：允许 `*p++` 作为调用实参、多声明符声明中每个声明符各有一处（且各自 p 不同）、同一语句里多个不同 p 的站点。依据：每个 p 在语句内只出现一次且地址从未被取，所以各站点之间、与调用求值之间没有未定序读写，把所有更新统一放在语句之后与原语句等价（调用内求值顺序不影响，因为每个 p 只被自己的站点读写）。需要补的条件：多声明符情形下，后面声明符的初始化式不得引用前面声明符改过的 p（`count_refs` 已保证 p 只出现一次）。
   - (c) 三元运算分支（`k ? *i++ : i0`）需要先做 if-conversion（把 `*i++` 的更新放在分支内），不是简单的前置/后置拆分，单独设计，我没有写草案规则。
2. **拒绝还是原样放行。** 另一种做法是对"不能改写"的站点不拒绝而是原样保留，由后面 QCP 阶段报错。我没有这样做，因为要求写的是"否则拒绝"，且放行会让工具输出里留下仍不可证的形式而不被察觉。
3. R23 对多声明符等情形的拒绝信息在 `lowering.json` / `stdout.txt` 里；如果要批准 R23b，请指明是否 RVV/NEON/x86 全部适用。

## 发现的问题与下一步

- R23 目标 kernel 里的 do-while `--batch` 由已有的 R15 处理，不属于 R23，行为与 v1.5 相同。
- `*p++` 作为调用实参在 `f32-igemm-minmax` 里出现，说明 R23b 对 RVV 的 gemm 类 kernel 有用；是否要，由决策项 1 决定。
- QEMU 7.2 riscv64 偶发段错误依旧（本轮 2/35 个 kernel 各 1 个 VLEN），原版与改写版同率（第 2 轮已测）；差分 harness 应把 rc≠0 当作需重跑的事件，我没有改 harness。
- 重试记录：RVV 差分最终运行中 `f32-dwconv-minmax`、`qs8-vadd-minmax` 段错误后单独重跑（见上）；mutants 第一次运行有 1 个 NO-BITE，已按上文说明修正期望并新增夹具后重跑；`compare16.py` 的退出码最初把被拒绝 kernel 的新文件算作意外，已改成只忽略被 R23 拒绝的 kernel 的新文件（有 R23 拒绝事件的 kernel 才豁免）。
- 首次实现时 3 个夹具失败（函数内 static 被 R17 先拒绝，while/do-while 条件被 normalize 先拒绝）：通过把 R23 放在 normalize 之前解决，使拒绝原因落在 R23。

---

# W05 报告（第 2 轮）：rvv_ptr_lower v1.5（x86 支持 + R17/R20/R21/R22 + 监督者复核意见）

## 结论

**完成。** 第 2 轮的 9 项要求全部落实：R20 只删"无任何引用且无 constructor/destructor/used 类属性"的函数，否则保留并记录原因；R17 的 `_mm*` 必须由 clang AST 确认来自编译器 builtin 或系统 intrinsic 头，用户自定义的 `_mm*` 以 STATIC 拒绝；R21 仅 `--isa x86` 启用（按 ISA 配置开关）。35 个 RVV + 40 个 NEON 输出与 v1.4 **逐字节相同（308/308，0 个新规则触发）**；规则夹具 15/15；x86 比特差分 OK。带 QEMU 的差分已跑：RVV 35 kernel × VLEN 128/256/512 的 QEMU 差分：两次全量运行各有 33 以上 OK，各有 1 个 kernel（第一次 `f32-vcmul`，第二次 `qs8-rdsum`）因降级版 ELF 偶发段错误而 CHECK；原版 ELF 同样偶发（300–600 次里 1–7 次），确认是 QEMU 偶发崩溃，两个 kernel 单独重跑均 OK，但**没有一次 35/35 全绿的运行**，见"QEMU 差分结果"；NEON 35 个与原版输出一致，3 个因**上游原始源码本身编译失败**无法比较，2 个没有上游 harness。

## 工作位置与不变量

- 工作副本：`work/rvv_ptr_lower/`（从仓库 `tools/rvv_ptr_lower/` v1.4 复制）。仓库原件未改动（`git status --short tools` 为空）。
- 版本串 `rvv_ptr_lower 1.5.0`。`rvv_ptr_lower.py` sha256 `c3bb9f0ab7a8a7db98c71422f523c92fe301fb5627fb66d61164257aa8401d26`，`config.json` sha256 `6f5c0d06fab424c8506614c651220871183420a7d77c734997ea63cfa5c88a37`。
- 没有 commit、push、切分支；没有手改任何 kernel 源码；输出全部来自工具。
- 与仓库 v1.4 的差异文件：`rvv_ptr_lower.py`、`config.json`、`README.zh-CN.md`、`validate.py`、`validate_neon.py` 修改；`validate_x86.py`、`rule_tests.py`、`stub-include/` 新增。

## 最终命令、退出码、日志

工作目录均为 `work/`，Zig 缓存 `work/zigcache`。`regress/final_rerun.sh`（先删除各输出目录再重跑）一次执行：

| 步骤 | 命令 | rc | 日志 / 输出 |
|---|---|---|---|
| 规则夹具（15 例） | `regress/rule_tests.sh` | 0 | `logs/rule-tests.log`，`regress/rule-tests/` |
| v1.4 基线（原件工具+基线配置） | `regress/go.sh <v1.4 tool> regress/out-v14c ...`（之前生成，未重做） | 0 | `logs/baseline-v14c.log`，`regress/out-v14c/` |
| v1.5 全量回归（35 RVV + 40 NEON） | `regress/go.sh rvv_ptr_lower regress/out-v15 logs/regress-v15.log` | 0 | `logs/regress-v15.log`，`regress/out-v15/` |
| 逐字节比较 | `python3 regress/compare.py regress/out-v14c regress/out-v15` | 0 | `logs/compare-v15.txt`：`identical=308 different=0 new_files=0`，`new-rule firings: 0`，`rc changes: 0` |
| x86 差分 | `regress/validate_x86.sh` | 0 | `logs/validate-x86.log` |
| RVV：确定性/语法/幂等 + QEMU 差分（VLEN 128/256/512，**不带** `--no-difftest`） | `regress/validate_all.sh` | 见下 | `logs/validate-rvv.log`，`regress/validate-rvv/validation.json` |
| NEON：qemu-aarch64 差分 | `regress/validate_neon.sh` | 1（见下，非工具问题） | `logs/validate-neon.log`，`regress/validate-neon/validation-neon.json` |

上游 harness：`research/sol-pipeline-comparison-20261030/sources/SALTy-rn`（be16280）。输入快照 sha256：`regress/rvv-src.sha256`、`regress/neon-src.sha256`。

## 第 2 轮每项限制：实现位置与测试结果

### 1. R20 的删除条件（`rvv_ptr_lower.py`：`PINNING_ATTR` 第 1244 行、`fn_refs` 第 1247 行、`r20` 第 1267 行起，保留原因在第 1328 行写入 `retained`）

- 候选：主文件顶层 `static inline` 定义（所有声明均 static，至少一个定义为 inline）。
- 引用判定：在**整个 AST 的其他顶层声明**里找 `DeclRefExpr`（调用、取地址、函数指针赋值、初始化式都算），另外计入 `alias("f")` 的 aliasee 和 `cleanup(f)` 的函数（它们没有 DeclRefExpr）。
- 属性钉住：`Constructor/Destructor/Used/Retain/Weak/WeakRef/Alias/IFunc/AsmLabel` 任一属性出现在该名字的任何声明上，均不删。
- 保留则写入 `normalization.json` 的 `r20_retained`：`{function, rule:"R20", reason}`，例如 `attribute: constructor`、`referenced by FunctionDecl al_name`、`referenced by static inline X`、`not reachable from any reference outside the static inline set: reference cycle kept conservatively`。只在 `--preprocessed` 时写出该字段，因此非预处理输出不受影响。
- 保守性（要求 7）：互相引用的环保持保留；自引用忽略；从外部引用或被钉住的函数出发做可达，不可达的活跃候选以"环保守保留"记录。不动点迭代删除。
- 测试（`rule_tests.py`，均 PASS，均同时查确定性和幂等性）：
  - 属性负控：constructor / destructor / used / retain / alias 目标 / cleanup 函数各一个，全部保留，只有 `dead_one` 被删；
  - 引用种类负控：被调用、取地址、函数指针赋值、数组初始化式引用的函数均保留；环 `cyc_a`/`cyc_b` 保留；链被整体删除；
  - 基础用例：未引用 / 链 / 递归 / 原型删除；非 static、非 inline、被引用的保留。
  - 负控有效性：对第 1 轮工具（`scratch/rvv_ptr_lower.py.r1`）重跑，它会删掉 `clean_f` 并使重新解析失败，说明夹具确实能咬住旧缺陷。
- 实际单元：`x86/preprocessed/f32-vabs-avx.exp.c`（`--preprocessed`）删除 31 个函数，剩余 `static inline` 5 个（被引用的）；`validate_x86.log` 中该单元 OK（确定性 True、幂等 True）。

### 2. R17 的 `_mm*` AST 确认（`normalize()`，第 974 行起；`system_intrinsic` 第 979 行；`system_dirs` 第 1232 行；R17 调用检查约第 1087 行）

- 确认条件：被调用声明是隐式（builtin），或名字以 `__builtin_` 开头，或其声明文件的 realpath 位于 clang resource include 目录或 libc include 目录下。
- 用户在 kernel 文件里**定义或声明**的 `_mm*` 函数不满足条件：把 `static const` 数组传给它时以规则 `STATIC` 拒绝，消息写明"not a compiler builtin or a function declared in a system intrinsic header"。
- `--preprocessed` 单元里系统头已展开，`_mm*` 声明位置不可确认，因此一律不通过（此时只有不含 `static const` 数组传入 `_mm*` 的单元才能通过 R17）。
- 测试（均 PASS）：正控——`static const` 表传给 `_mm256_loadu_ps`（非预处理，真的 `immintrin.h`）被改写；负控——用户定义 `_mm_my_load` 收到该表被拒；`_mm_ext` 仅在 kernel 文件声明，被拒。负控有效性：第 1 轮工具（只看名字前缀）接受用户定义的 `_mm_*`。
- **残留缺口**：`v`/`__builtin` 前缀仍是只看名字（v1.4 行为）。若要同样用 AST 确认，会改变 RVV/NEON 的现有输出，所以没有动；README 信任边界已写明。

### 3. R21 仅 x86（`config.json`：`isa.rvv.enable_r21=false`，`isa.neon.enable_r21=false`，`isa.x86.enable_r21=true`；`lower_file` 第 1542 行 `if cfg.get("enable_r21")`）

- 测试：`rule_tests.py` 的 "R21 is off for --isa neon" 负控（同一变量重复实参，neon 下不动）PASS；x86 上 R21 用例（声明初始化式、赋值、表达式语句、三次使用、嵌套块、循环体块；拒绝：嵌套调用、`if` 条件、无花括号循环体、实参含调用）PASS；x86 `f32-vlrelu-avx-u16` 触发 R17、R21，差分比特相同。
- 回归证明：RVV 35 + NEON 40 的 308 个输出文件（含 `.lowered.c`、`qcp_rvv_ptr_ops*.h`、`lowering.json`/`normalization.json`、stdout、rc）与 v1.4 逐字节相同（版本串与 json `tool` 字段在比较时已归一，见 `regress/compare.py`）。第 1 轮 R21 对 RVV 开启时改了 3 个 kernel 的输出，现在已恢复：`f32-vlrelu`、`f32-vrndne`、`qs8-rsum` 的输出与 v1.4 相同。

### 4. 其余要求

- `where` 格式保持 `/*@ where <形参>=&<实参变量> */`（要求 5）。
- R22 按被调函数名匹配 `heap_write_regex`：README 信任边界已写明"漏标只会让证明失败，不会产生错误的证明"（要求 6）。
- 日志命名：neon/x86 保持 `normalization.json`（要求 8）。
- README：规则表更新（R17、R20、R21），新增信任边界条目（R22 名字匹配、R20 保守边界、R17 `_mm` 确认），更正桩头说明（桩既用于解析，也用于编译差分 harness，因为本机没有 pthreadpool 子模块）。

## QEMU 差分结果（要求 9）

### RVV（`validate.py regress/rvv-src`，每个 kernel：原版与降级版各编入上游 harness，VLEN 128/256/512 下 stdout 逐字节相同，含每个 static 缓冲区的 FNV-1a 哈希）

- 第一次全量运行（`final_rerun.sh` 内）：34 OK，1 CHECK。备份：`logs/validate-rvv-run1-vcmul-flake.log`、`logs/validate-rvv-run1-validation.json`。CHECK 的是 `f32-vcmul`：降级版在 VLEN 256 下 rc=-11（段错误），其余 VLEN 与原版全部一致。
- 调查：该 kernel 的 `.lowered.c` 与 v1.4 输出逐字节相同（sha256 `9b9ec967…a5a9a2`，R21 对 RVV 关闭）。单独运行 `validate.py --only f32-vcmul` 全部 OK（`scratch/vc/`）。对同一份 ELF 在 qemu-riscv64 上各跑 300 次（`scratch/vcmul3.sh`，结果 `logs/vcmul-flake.log`）：

  | | VLEN128 | VLEN256 | VLEN512 |
  |---|---|---|---|
  | 降级版失败次数 / 300 | 2 | 1 | 2 |
  | 原版失败次数 / 300 | 1 | 0 | 1 |

  原版二进制在 VLEN 128/512 同样偶发段错误，失败率约 0.3–0.7%，与降级无关、与 VLEN 无关。结论：QEMU 7.2 的偶发崩溃，不是工具缺陷；单次失败不能算降级版有错，也不能因此忽略——我保留了失败运行的日志并重跑。（为什么 QEMU 偶发崩溃本身没有深究。）
- 第二次全量运行（`scratch/rvv_rerun.sh`，删除 `regress/validate-rvv` 后重跑）：34 OK，1 CHECK，这次是 `qs8-rdsum`：降级版在 VLEN 128 下 rc=-11，其余 VLEN 与原版一致。备份：`logs/validate-rvv-run2-rdsum-flake.log`、`logs/validate-rvv-run2-validation.json`。同样对该 ELF 在 VLEN 128 各跑 600 次：降级版失败 3 次，原版失败 7 次（`logs/vcmul-flake.log` 末尾）——原版同样偶发，确认为同一个 QEMU 偶发崩溃，不是降级造成。
- 重试：`validate.py regress/rvv-src --only f32-vcmul qs8-rdsum`（`scratch/retry.sh`，日志 `logs/validate-rvv-retry.log`，输出 `regress/validate-rvv-retry/`）：两个都 OK，rc=0。
- **结论**：35 个 kernel 在 VLEN 128/256/512 下，原版与降级版的 stdout（含所有缓冲区哈希）都曾逐字节一致；但**没有一次 35/35 一次性全绿的运行**——两次全量运行各有 1 个因 QEMU 偶发崩溃而 CHECK，由单独重跑补上。其余 33 个 kernel 在两次全量运行中均 OK。`validate-rvv.log`（当前的）= 第二次全量运行，rc=1。

### NEON（`validate_neon.py --normalized-dir regress/out-v15/neon`，qemu-aarch64 差分）

- 35 个 kernel：原版与规范化版 stdout 逐字节相同（`identical=35`）。
- 3 个 `DIFFERENT/ERROR` 是**上游原始源码在 clang 20 下编译失败**，与工具无关：`f32-spmm-minmax`（`xnn_prefetch_to_l1` 未声明）、`qs8-rdsum`、`qu8-rdsum`（`floor` 未声明）。工具对这三个文件的规范化输出与 v1.4 逐字节相同，但没有运行时差分证据。
- 2 个 `NO-HARNESS`：上游没有对应 harness 文件（如 `qd8-f32-qc8w-gemm-minmax`）。
- 日志里 `identical False` 的 4 个（`f32-dwconv-minmax`、`f32-igemm-minmax`、`qd8-f32-qc4w-gemm-minmax`、`qs8-qc8w-gemm-minmax-fp32`）：输出一致，第二列 False 是原版 NEON 在上游（RVV 布局）harness 下自己打印 `FAIL`（权重布局是 RVV 的）。差分比较是"原版与规范化版输出相同"，所以这些 kernel 的比较仍然有效，但 harness 的 PASS 判定对它们没有意义。
- 汇总：`identical=35 different_or_error=3 no_harness=2`，脚本 rc=1（因那 3 个编译失败）。

### x86（`validate_x86.py`，gcc `-mavx -O2 -ffp-contract=off`）

随机输入含 quiet/signalling NaN、±0、±inf、非规格数、任意位模式；n=1..70；每个 n 60 组；输出缓冲两端有 guard；比较原始输出字节。

| kernel | 触发规则 | 确定性 | 幂等 | 原版 vs 改写版 |
|---|---|---|---|---|
| `f32-vabs-avx.c`（u8/u16/u24） | R22 | 是 | 是 | 比特相同（token 不变，自检通过） |
| `f32-vlrelu-avx-u16.c`（8 个 slope） | R17、R21 | 是 | 是 | 比特相同 |
| `x86/preprocessed/f32-vabs-avx.exp.c` | R20×31、R21×2 条日志、R22×11 | 是 | 是 | 只测解析/规则行为，没有做 gcc 比特差分（删除的是不可达函数） |

## 规则表（完整表见 `rvv_ptr_lower/README.zh-CN.md`）

| 规则 | 改写形式 | 语义依据 | 拒绝/保留条件 |
|---|---|---|---|
| R17（扩展） | `static const` 数组参数的 intrinsic 调用，前缀增加 `_mm` | 只扩大识别范围，不改语义 | `_mm*` 必须由 AST 确认是 builtin 或系统 intrinsic 头声明，否则 STATIC |
| R20 | 预处理单元里删除顶层 `static inline` 函数（含原型），迭代到不动点 | 不可达的 `static inline` 不影响可观察行为；QCP 前端对未引用的会出错 | 只在 `--preprocessed`；有引用或钉住属性则保留并记录；环保守保留 |
| R21 | 同一按值向量变量在一次调用的实参中重复出现时，从第 2 次起在语句前插入 `T qcpv_dupN = v;` | 按值传递本就是复制 | 仅 `--isa x86`；调用形态受限，其他形态以 `R21` 拒绝 |
| R22 | 在包装调用后插入 `/*@ where p=&v */` | 只加注释，token 序列不变（工具内自检） | 实参必须是单个变量；已有 `/*@ where` 跳过 |

## 发现的问题与下一步

- **QEMU 7.2 riscv64 用户态偶发段错误**（`f32-vcmul`、`qs8-rdsum`，原版与降级版同率）：差分 harness 应把"rc≠0"当作需要重跑的事件而不是通过；我没有改 harness 的重试策略，只在报告里记录。
- **R17 的 `v`/`__builtin` 前缀仍只看名字**，AST 确认只覆盖 `_mm`；要覆盖需改 RVV/NEON 现有输出，由监督者决定。
- **`--preprocessed` 下 `_mm*` 无法确认**，会被拒绝；预处理单元要用 R17 时需要给 `__builtin_`-形式的 intrinsic 或改用非预处理路径。
- **NEON 的 3 个上游源码编译失败**（`f32-spmm-minmax`、`qs8-rdsum`、`qu8-rdsum`）：上游 SALTy 源码本身有 bug 线索（缺少 `xnn_prefetch_to_l1` 声明和 `<math.h>`），需要上游修；工具不改源码。
- **日志 `line` 相对各阶段输入**，不是原始文件行号；目前没有映射。
- **脚本环境事项**：本 worker 的 Bash 工具会拒绝复合命令、`$VAR`、进程替换，并把命令里的 `!=` 改写成 `\!=`（曾弄坏过一次 `rvv_ptr_lower.py`，已修复并重新验证），所以所有回归都以脚本文件运行；不影响结果。
- **重试记录**：(a) 第一次基线 `out-v14` 被污染，已弃用，改用 `out-v14c`；(b) harness 编译最初全部失败（pthreadpool.h 缺失），为 `validate.py`/`validate_neon.py` 加桩头路径后重跑；(c) `validate_neon.py` 最初对无 harness 的 kernel 崩溃，加了 NO-HARNESS 处理；(d) qemu-aarch64 路径最初指到不存在的 `/tmp/saltyrn-tools/...`，改为仓库内的 `tools/qemu-aarch64-static`；(e) 编辑注释期间曾终止并重启全量重跑，使最终重跑使用最终文件；(f) `f32-vcmul` 的偶发失败（见上）。
- **下一步**：监督者复核后，把 `work/rvv_ptr_lower/` 合入 `tools/rvv_ptr_lower/`（我没有修改仓库）。

## 文件索引

- 工具：`rvv_ptr_lower/`（`rvv_ptr_lower.py`、`config.json`、`stub-include/pthreadpool.h`、`validate.py`、`validate_neon.py`、`validate_x86.py`、`rule_tests.py`、`README.zh-CN.md`）
- 回归：`regress/`（`go.sh`、`run_tool.py`、`make_configs.py`、`compare.py`、`final_rerun.sh`、`out-v14c/`、`out-v15/`、`validate-rvv/`、`validate-neon/`、`validate-x86/`、`rule-tests/`）
- x86 样例输出：`x86/vabs/`、`x86/vlrelu/`、`x86/preprocessed/`
- 日志：`logs/`（`round1/` 为第 1 轮备份，含 `REPORT-round1.md`；`vcmul-flake.log` 为 QEMU 偶发失败统计）
