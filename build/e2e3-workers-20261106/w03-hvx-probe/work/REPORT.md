# W03 报告：HVX shim 最小 probe 与语义可建模性调查

## 结论
**完成（Step 1）：** XNNPACK `s8-rmax-hvx-u256-acc2.c`（原版、逐字节未改）经规则工具 `hvx_ptr_lower`（0.1-draft）降低后，
QCP 生成的 175 条 kernel VC 与 5 条 `equivalent` VC 全部证明（含 16 条策略可靠性证明共 212 个义务，无 Admitted/Axiom/Parameter），
`Print Assumptions` 只出现白名单公理，非空性见证通过；`proof/check.py` 从空目录运行 rc=0。
Part 2（调查）已完成，但因无网络，qf32 / QEMU 的相关说法多数是 [推断]/[未验证]（见第 3 节）。
**需监督者裁定的两件事：** H7（UB 细化，见 2.3）；以及 SUPERVISOR-NOTICE 提出的"hvx_ptr_lower 不进最终包、P4 改为人工审核补丁"的重构尚未做（见 2.4、第 5 节）。

## 1. 最终命令与证据
- 命令：`python3 s8-rmax-hvx-v2/proof/check.py --jobs 32 --run-dir <空目录>`（通过 `tools/runcheck.py <name>` 调用，运行前删除运行目录）。
- **最终运行：`runs/r3`，日志 `logs/check_r3.log`，rc=0（见"r3 结果"一节）。**（r3 是在全部文档/注释/ledger 改动之后的从空目录运行。）
- 前一次完整运行：`runs/r2`，日志 `logs/check_r2.log`，rc=0，`status.json` 九项门禁全为 true：
  identity、rule_tool_output_matches_lowered、unit_preparation、qcp_goals_match_lowered、strategy_goals_match_lowered、
  call_closure、final_check_modules、print_assumptions、nonemptiness_witness；9 个 Coq 模块。
- 失败过的运行：`runs/r1`（`--update-lowered`，equivalent_proof 的两条 VC 未收尾；已修复后重跑为 r2）。
- 负面测试（有意植入缺陷，必须被指定门禁拒绝）：
  - `contract`（被调函数合同与已证函数体合同不一致）→ rc=1，闭包门禁（`logs/neg_contract.log`："Signature/contract mismatch …"）。
  - `admitted`（一条 VC 以 Admitted 收尾）→ rc=1，禁用文本门禁（`logs/neg_admitted.log`）。
  - `empty`（Require 加 `n > 5`，不可满足）→ 见 `logs/neg_empty.log`（尾部 rc= 行；预期 rc≠0，由见证门禁拒绝）。结果见下方"empty 结果"。
  - `nobody` 未运行（构造无意义）。

### 包内容（`s8-rmax-hvx-v2/`）
| 项 | 值 |
|---|---|
| `impl/s8-rmax-hvx-u256-acc2.c` sha256 | `5c5b57b8528f3fad9ab10a490c3ea8e719b50cdd0e88daea90029ad489508174`（逐字节原版） |
| `impl/s8-hvx.h` sha256 | `ac223d9e615192c994098cfa341fec0b4c9c677136fb641cc803fe79494d48d9` |
| `proof/tool/hvx_ptr_lower.py` sha256 | `93c03fb889577a5b1b10c5c71bc368f7aa353802675c23bf29340cf3f276ae5a` |
| shim 树 / stub 树 sha256 | `938501259daec27e54df4b671b64a5a5f35e0f4e7f893e7b81e4e6617a96c802` / `16033327fd8bfc07705c28ba93a20bb5ff781e53de19e3ac90f45510e4d12b40` |
| `proof/bridge/HvxRmax/HvxModel.v`（HVX 向量 lane 模型与具名函数 `hvx_vmax`、`hvx_vror`、`lmax`/`rmax`/`hmax`、蝶形引理）sha256 | `b0b6b68c22aa36c97f4cc64c17e4707db35cf7ef11b7a23037ab4b6e7bc65b02` |
| `spec.c` / `spec/observation.v` / `proof/bridge/callee.c` sha256 | `84e6a829…ea0b` / `49768e98…bd5f` / `d37eb1d0…faf`（完整值见命令输出，不入 ledger 哈希） |
- `spec.c` 只含 `equivalent(n, input, output)`：Require `0 < n && input != 0 && output != 0 && CharArray::full(input,n,L) * CharArray::full(output,1,[o])`；
  Ensure `__return == 1 && outputs_related(R,o,L) && …`；调用 `xnn_s8_rmax_ukernel__hvx_u256_acc2(n*sizeof(int8_t),input,output,NULL) /*@ where o = o */`。
- `spec/observation.v`：`rmax o L := fold_left Z.max L o`；`outputs_related R o L := R = [rmax o L]`（int8 精确相等）。
- `ledger.json`：环境前提（HVX 128B、`-mcpu hexagonv67+hvxv68+hvx_length128b`、`__HVX_ARCH__`=68、QEMU v67 测试）、`conditions: []`、新增 `refinements`（H7）、limits、trusted_base、witness。
- 不引入 `vsetvl`（HVX 向量长度固定 1024 位，无尾部非确定性）；多 VLEN 要求只适用于 RVV，本 kernel 为 HVX。

## 2. 修改清单
### 2.1 规则工具输出（`proof/lowered/`，由 check.py 重新运行工具并逐字节比较）
工具日志 `proof/lowered/…/s8-rmax-hvx-u256-acc2.lowering.json`：37 处改写：R4×11、F1×9、R1×4、F2×3、P4×3、H7×2、F3×1、P1×1、R2×1、R8×1、P2×1。
规则与语义依据见 `proof/tool/README.zh-CN.md`（副本 `tools/hvx_ptr_lower/README.zh-CN.md`）。
工具无语义保持证明；改写结果由 QEMU 差分验证（见第 4 节）。幂等性：P2/P3/P4 的匹配模式不会出现在输出中，但没有自动化的幂等测试（README 已写明）。

### 2.2 注解与证明（均不改变 C 记号序列，`prepare.build_unit` 检查）
- `proof/bridge/annotations.txt`：辅助函数合同、循环不变式、ghost 断言（`Zlength L`、params store、W/`qcpv_t17` ghost、`Zlength V0/V1`）、Assert 里重述的纯事实（QCP 的 Assert 丢帧，见第 5 节）。
- `proof/bridge/HvxRmax/`：`HvxModel.v`、16 条策略的可靠性证明、`rmax_proof_auto.v`/`rmax_proof_manual.v`（175 条 VC）、`equivalent_proof.v`（5 条）；part5/6/7 辅助引理。
- 把 `rmax` 的定义移到 `spec/observation.v`（观察关系属于 spec 侧）。
- `proof/witness/NonEmpty.v`：n=1，input=4，output=5，L=[0]，o=0 的具体内存满足 `equivalent` 的前置条件；`gates.py` 对见证语句与 QCP 生成的 `equivalent_safety_wit_1` 的假设交叉核对。
- `proof/assumptions-allowlist.txt`（本包用到的公理：`CNotation.{LE_arrow_field_congr, RE_addr_of_congr, eval_addr_expr, eval_addr_expr_congr, sizeof_alias_type, sizeof_enum_type, sizeof_struct_type, sizeof_union_type}`、
  `ClassicalDedekindReals.{sig_forall_dec, sig_not_dec}`、`Classical_Prop.classic`、`FunctionalExtensionality.functional_extensionality_dep`、`PropExtensionality.propositional_extensionality`、`SeparationLogic.Snaive_C_Rules64.eval_addr`；
  `addr_of_LE_var_not_zero` 在白名单中但未用到）。

### 2.3 新增条件 / 精化（需监督者审核）
- **新增条件：无。** `ledger.json: conditions = []`，没有输入被排除，没有规格被弱化。
- **H7（UB 细化，候选，已在 `spec.c` 头部用 `[VEKTO-C-候选] H7` 标记）：** 原版 `xnn_reduce_max_s8`（`impl/s8-hvx.h`）返回 `float`
  （由 `uint8_t` lane 0 转换），调用方再转成 `int8_t`。当最大值为负时，128..255 超出 `int8_t` 范围，C 里是未定义行为：
  zig cc 在 hexagon -O0 默认启用 UBSan，报 float-cast-overflow 并 panic（`difftest/err_hex_ubsan.txt`：`238 is outside the range of representable values of type 'signed char'`）；关闭 UBSan 的 -O0 以及 -O1/-O2 实际回绕。
  规则 H7 把返回类型改为 `int`，把 UB 细化为回绕；证明针对降低后的程序。这是**对原始 C 语义的一次精化**，不是对输入域的缩小，
  也未改变 `hexagon -O0..O2` 的实测结果（原版 vs 降低版一致，见第 4 节）。原始"UB"事实保留在此处和 ledger。
  依据：L1 流程的第一步是看原代码本身是否接受该输入——XNNPACK 在这些输入上运行并产出回绕后的结果；是否算 bug 线索由监督者判断。

### 2.4 规则与统一工具 `rvv_ptr_lower` 的对应（回应 SUPERVISOR-NOTICE）
| 本工具规则 | 统一工具对应 | 说明 |
|---|---|---|
| R1–R8、R11 | R1–R8、R11（编号和语义一致） | 本工具的实现按同一规则表写成 |
| P2（`T x=*p++;`） | R23 | 已合入 |
| P3（`do{B}while(--v!=K)`） | R15 | 已合入 |
| P4（守卫 + do-while ⇒ while） | **无**；用户决定改为人工审核的兼容改写 | 需改为 `manual-rewrites/` 下的补丁加说明；**本轮未做**。语义依据与 QCP 段错误最小复现见第 5 节 |
| P0（只处理入口可达函数） | 部分对应 R20（删除不可达 static inline） | R20 只处理 static inline；P0 剪枝所有不可达函数；需裁定 |
| F1–F3（向量参数/返回改为指针、入口拷贝） | **无**（R22 只加 `where` 注解） | HVX 的 `xnn_simd_*` 包装函数按值传递向量并返回向量，需要这三条；需裁定 |
| P1（`*(uint8_t*)&v` ⇒ lane0 提取） | **无** | HVX 的 set1 用法；需裁定 |
| load、lane0（向量 load、标量提取的 op 记录） | **无**（统一工具对 RVV 内建有等价通用处理） | 需裁定 |
| H7（float 返回 UB 精化） | **无** | 需裁定，见 2.3 |
`hvx_ptr_lower` 不能出现在最终包里（用户决定）；当前包仍带 `proof/tool/hvx_ptr_lower.py`，这是 probe 阶段的产物，重构见第 5 节。

### 2.5 intrinsic 合同与 SUPERVISOR-NOTICE（intrinsic 不再要求函数体证明）
- 已证明的 intrinsic shim 函数体保留（`vmax.b`、`vror`、`vsplat`、非对齐加载、copy 的合同加已证函数体，行为即对 128 lane 数组的逐 lane 操作）；按通知不再为 intrinsic 函数体花时间。
- 合同写成"输出 lane = 具名 Coq 函数（输入 lane）"：`hvx_vmax`、`hvx_vror`（`HvxModel.v`，sha256 见上）。
  `difftest/unit_ops.c` 在 qemu-hexagon v67 上打印本 kernel 用到的原语的可观察语义（vror 方向、vsplat_b 只用低字节、vmax_b 有符号），据此写出 `hvx_vmax`/`hvx_vror`；kernel 级差分见第 4 节。
  尚未把 `HvxModel.v` 拆成"每 ISA 共享 intrinsic 合同库"的独立文件，也没有对 `hvx_vmax`/`hvx_vror` 做逐函数的随机/穷举表（`unit_ops.c` 只覆盖本 kernel 用到的操作），属于剩余工作。

## 3. Part 2 调查结果
完整笔记 `notes/part2-research.md`。本轮网络被拒（WebSearch/WebFetch 三次），**无抓取 URL**；下面所有关于 Qualcomm 文档与 QEMU 上游的说法都是 [未验证]。
标签：[源码] XNNPACK 树；[头文件] zig clang 20.1.2 的 `hvx_hexagon_protos.h`；[实测] 本机编译/QEMU；[模型] 假设布局下的 Python 仿真；[推断]；[未验证]。

### 3.1 qf32 的使用面与可建模性
- 使用面 [源码]：`simd/f32-hvx.h`（add/mul/fmadd/fnmadd/fmsub/sub/reduce_add 在 `__HVX_ARCH__ < 81` 走 qf32，`>=81` 走 IEEE sf）；
  f32-gemm / f32-igemm `*-hvx-broadcast`（各 28 个生成文件，累加器全程 qf32）、f32-rsum hvx（5）、qs8-qc8w-gemm/igemm fp32-hvx（33/24，`rescale_fp32` 用 `vmpy_qf32` 与 `Vsf_equals_Vqf32`）、`intrinsics-polyfill.h` 的 `fast_inverse__vsf`。
  `xnn_fmadd_f32` 在 <81 是 qf32 乘 + qf32 加（无中间 IEEE 舍入），`>=81` 是两次 IEEE 舍入，与 AVX 的真 FMA 不同；而 `XNN_SIMD_HAS_NATIVE_FMA` 对两者都为 0。
- 公开文档：头文件里只有语法（`Vd.qf32=vmpy(Vu.sf,Vv.sf)`），**没有语义/舍入/特殊值说明** [头文件]。**没有找到可验证的逐位公开规范**；Qualcomm 手册是否有，[未验证]。
- 布局假设 [推断]：高 24 位有符号尾数 + 低 8 位指数；`fast_inverse__vsf` 里三个常量按此解码恰为 1.0、24/17、−8/17（Halide 式线性初值 48/17−32/17·d 的缩放），是间接支持，不是规范。
- Flocq：IEEE sf（`>=81`）可直接用 `Binary.binary32` / `round_generic` + `FLT_exp (-149) 24`；qf32 只能建成参数化的 `FLX_exp p` 加舍入函数，p 与舍入方向未知，Inf/NaN/0/denormal 的编码未知，输入域须限定为有限、正规化、不溢出，并显式写成前置条件。
  估计工作量 [推断]：IEEE 部分 1–2 天，参数化 qf32 + 误差界 3–5 天。建议用"契约式"建模（`Vsf_equals_Vqf32(…)` = 实数结果舍入 + 误差项），在 QCP 注释里用 `VEKTO-ASSUMED:` 标记。
- 工具链 [实测]：zig clang 20.1.2 的 hexagon 特性到 hvxv79，没有 v81；qf32 内联函数需 `+hvx_qfloat`（如 `-mcpu=hexagonv73+hvxv73+hvx_length128b+hvx_qfloat`），`Q6_Vsf_v*` 需 `+hvx_ieee_fp`，zig 不认，故 `__HVX_ARCH__>=81` 分支在本机工具链上无法编译。

### 3.2 QEMU 7.2（≤ v67）不能运行的路径怎么标记
- [实测] 本机 `qemu-hexagon-static` 7.2.0 只有 v67 CPU，519 个 `V6_` 指令名里没有任何 qf/sf/hf 指令。
- [源码] 本地 QEMU 9.2.4 源码有 v68–v73 CPU 模型，但全树没有 qf32 / IEEE-HVX 浮点指令。监督者对 11.1.3（`-cpu v73`）的实测：整数 HVX 正常，qf32 指令 illegal instruction；没有 v79/v81。
- 建议（[推断]）：每个 kernel/内联函数打 `EXEC_LEVEL` 标签：`QEMU67-RUN`（可差分，如 vlut32、整数 vrmpy、vmux、vpack）、
  `QEMU73-RUN`（需 QEMU ≥ 9/11 的 v68–v73 整数指令）、`QEMU67-NOBUILD`（编译器可编码但 v67 不支持，如 `Q6_Vw_equals_Vsf`、`>=73` 的 round/trunc）、
  `HW-ONLY-QF`（qf32）、`HW-ONLY-IEEE`（v81）、`PROOF-ONLY`（仅 Coq 证明，用契约）；
  每个义务带 `exec_level`、`spec_source`（public/reverse-engineered/assumed）、`precision_assumption`；凡 assumed 的在 QCP 注释里用 `VEKTO-ASSUMED:`。
  ledger 里这些前提须标成"未经执行验证的建模前提"。

### 3.3 `xnn_div_f32`（`a * fast_inverse(b)`）
- [源码] `intrinsics-polyfill.h:406-452`：用整数减法从 `vin` 的指数字段构造缩放因子归一到 [1,2)，初值 `T1 + T2*d`，3 次牛顿迭代（`X0 += X0*(1−X0*d)`），再乘回缩放因子；`xnn_div_f32` 再乘 `a`。
- [模型] 假设 F22 + RNE：对 1/b 最大误差约 4–5 ulp（若 qf32 保留更多位约 1–2 ulp），`div` 再加约 0.5–1 ulp；高度依赖假设，**不能当硬件误差**。
- 特殊值 [推断]：±0 不会得到 ±Inf；denormal、±Inf、NaN、|b| ≥ 2^126 均不正确，NaN 不传播；负数的符号处理未确认。
- 可建模性：逐位模型不可行（没有规范也没有可运行的模拟器）。建议契约式：`|div(a,b) − a/b| ≤ N ulp`，仅对 b 为正规化、有限、非零且 |b| < 2^126 成立，N ≥ 8 作保守值，必须有实机数据才能确认；含 div 的 kernel 标 `PROOF-ONLY`。XNNPACK 自己把 `XNN_SIMD_HAVE_RCP_F32` 设为 0，说明上层不假设 rcp 精度。

### 3.4 E2 候选的 HVX 可建模性与可验证性
五个候选（qs8-vprelu、f32-vsigmoid、f32-velu、f32-ibilinear、x8-lut）的 `gen/` 和模板里**都没有 HVX 版本** [源码]；整个 `X/src` 里没有 `vlut/vgather/vscatter` 用法。
| kernel | HVX 路线 | 难度 [推断] |
|---|---|---|
| **x8-lut** | `vlut32/vlut32or`，8 次覆盖 256 项；标量版 `output[i]=table[input[i]]` 即规格 | **最容易**：纯整数，无浮点；[实测] `scratch/lut.c` 在 QEMU 7.2 v67 上 200 次随机、25600 lane，0 不匹配（表重排布局由 QEMU 行为反推，真机一致性 [未验证]） |
| qs8-vprelu | unpack、vsub、vmpyi、vcmp_gt、vmux、int→float、浮点乘、min/max、float→int、pack_sat | moderate–hard：int↔float 取整语义（`Vw_equals_Vsf` 的取整模式）与 magic-bias 在 qf32 下是否仍成立 |
| f32-ibilinear | simd 包装的 sub/mul/add + 非对齐 load/store | moderate：kernel 最简单，成本在 qf32 精度假设（`Vsf_equals_Vqf32(vmpy_qf32)` 是否等价 IEEE 乘 [未验证]） |
| f32-velu | mul/fmadd/vasl/vcmp+vmux/max，多项式 | hard：fmadd 与 AVX 真 FMA 不同，误差界要重推 |
| f32-vsigmoid | 同 velu + `div`（落到 `xnn_div_f32`）| hardest |
**推荐：x8-lut 作为 E2 的 HVX 例子**（纯整数、有标量参考、有可运行的 QEMU v67 差分锚点）；其次 qs8-vprelu 的整数部分。
跨 ISA 的浮点等价（HVX <81 的 qf32 vs AVX FMA）只能证带误差界的关系，不能证逐位相等 [模型]：标量 Hexagon 的 `fmaf`/`a*b+c` 在 `-ffp-contract=fast` 下融合 [实测]；qf32 链既不总等于融合也不总等于分开舍入 [模型]。

## 4. 差分测试（kernel 级）
- qemu-hexagon v67 运行**原版 kernel**（O0/O1/O2）对标量 oracle：6336 个用例一致（`difftest/out_hex_*.txt` 与 `out_oracle.txt`）。
  例外：-O0 下，最大值为负的输入触发 H7 描述的 UBSan float-cast-overflow（`err_hex_ubsan.txt`）。
- qemu 运行**降低后的 kernel**（O0/O2）：与原版结果一致（`out_lowered_hex_*.txt`）。
- x86 差分（`difftest/build_x86_shim.sh runs/r2`）：用 check.py 实际证明的 QCP 单元（shim 函数体 + 降低后 kernel，预处理后）原生编译，ASan+UBSan，O0/O2，
  6336 例与 qemu-hexagon(原版) 及 oracle 全部一致。
- 这些都是测试，不是证明；它们校验"证明的程序 = 原版 kernel 的行为"这条链的工具与 shim 环节。

## 5. 发现的问题与下一步
### QCP 缺陷 / 线索
1. **段错误：** `for` 循环之后跟 `if (c) { do { … } while (c'); }`（if 的 false 路径可行）时，qcp 在最后的控制流合并处 SIGSEGV。
   最小化约 12 个变体（a–m，`scratch/q4/`）：单独 `if{do-while}`、去掉前一个 for、把尾部写成 `while (c) {…}`，均不崩。证据 `logs/q4*.log`、`logs/q3_gdb.log`。
   当前规避为工具规则 P4（`if (v != K) { do B while (--v != K); }` ⇒ `while (v != K) { B; v -= 1; }`；依据：守卫成立时 do-while 的第一轮即 while 的第一轮，
   每轮 B 后先递减再判断，两者相同；拒绝含 `continue` 的 B 与有副作用的守卫）。**按用户决定应改成人工审核补丁**。
2. **Assert 丢帧：** `/*@ Assert … */` 之后，之前由 With/Require 带来的纯事实不再可用，需要在 Assert 中重述。
3. **陈旧事实存在量词：** VC 中出现对旧值的存在量词，需要 ghost 绑定（`where`）才能证。
4. 其它：QCP 的 `%` 是 `Z.rem`，`lia` 不能直接证 `(n*1) % 1 = 0`，需 `Z.rem_1_r`（证明技巧，非缺陷）。
5. XNNPACK 侧线索：`xnn_reduce_max_s8` 的 float 返回 + `int8_t` 转换为 UB（H7）；`f32-hvx.h` 的 `XNN_SIMD_NUM_RCP_ITER_F32` 被定义了两次（1 和 2），疑为笔误 [源码]。

### 下一步（需监督者决定）
1. 按 SUPERVISOR-NOTICE：把 P4 改成 `manual-rewrites/` 补丁加说明，作用于统一工具 `rvv_ptr_lower` 的输出（该工具是否支持 HVX 需另议；F1–F3、P1、load/lane0、H7 无对应规则，见 2.4）；hvx_ptr_lower 移出最终包。
2. 把 `HvxModel.v` 拆成共享 intrinsic 合同库并记录 sha256，对 `hvx_vmax`/`hvx_vror` 做逐函数差分表。
3. 下一轮若允许联网：核实 qf32 官方文档与 QEMU 上游状态，引用写 URL 与访问日期；先做 x8-lut 的 HVX 版 `equivalent`（整数优先）。
4. 浮点 HVX 没有可执行的差分对象（QEMU 11 也没有 qfloat），若做，qf32 语义必须标为"未经执行验证的建模前提"。

## 6. 重试记录
- `full_char_range` 的做法尝试了 4 次后放弃（改用 Zlength + 数组 lane 契约）；VC 生成从 q5 迭代到 q11（`logs/q3_run*.log`）；先试过不用 Assert 的写法，因帧丢失失败。
- 发现 QCP 的 `%` 为 `Z.rem` 之前，若干 `lia` 失败；t38 的 Qed 转换爆炸，用 `hb` 等式拆分解决。
- 本轮 check.py 开发中的失败：缺少目标文件时 update 模式崩溃（移动禁用文本检查）；FORBIDDEN 正则误匹配 AUXLib 导入中的 `Axioms`（改为语句位置匹配）；`equivalent_proof.v` 的 `entailer!` 多余、`Z.mul_1_r`/`Z.rem_1_r` 缺失；白名单路径写成相对路径。
- `negtest empty` 第一次因会话中断被杀（无 rc 行），重新运行。
- 沙箱限制：含 `$VAR`/`$?`/子 shell 的命令被拒，改用 Python 包装脚本。
- OOM：未出现。

## r3 结果
`runs/r3`，`logs/check_r3.log`：**rc=0**，`passed: true`，九项门禁全为 true，9 个模块。这是在 spec.c 的 H7 标记、ledger 的 refinements、白名单头注释、工具 README 全部改完之后，从空运行目录（`--jobs 32`，无 `--update-lowered`）得到的最终运行。
过程说明：我曾误以为 r3 中途死亡（用 `ps` 判断，沙箱里看不到该进程），因此又启动了 `runs/r4`（`logs/check_r4.log`）作为重复运行；r3 实际已完成。r4 同样从空目录运行完成：`logs/check_r4.log` rc=0，门禁全过。

## empty 结果
`logs/neg_empty.log`：rc=1。VC 的证明仍然有效（前提为假），见证门禁在编译 `Witness.v` 时失败（无法为 `n>5`、`n=1` 的具体实例给出见证），符合预期：不可满足的 Require 被拒绝。
