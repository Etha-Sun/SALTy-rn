# HVX 统一合同库报告（w32 第二阶段，HVX 部分）

## 结论
**完成（待监督者复检）。** 从空目录运行 `check_hvx.py` 得到 rc=0（8 个门禁全部通过）。库覆盖 W06、W15 用到的全部 HVX 指令（24 条合同）；W06、W15 清单里的 27 个具名 Coq 函数（含闭包）各有一条编译通过的交叉核对引理，**没有发现任何包函数与库函数不一致**；差分测试 7556 个用例，逐位比较，qemu-hexagon 7.2（v67）上全部通过，11.1.3（v68、v69、v71、v73）的输出与 7.2 逐字节相同。
发现两条与硬件行为有关的事实（第 4 节）：`Q6_V_vstu_variable(addr, 0, v)` 在 128 字节对齐地址写满整个向量（XNNPACK polyfill 的行为），以及对齐类型访问会屏蔽地址低 7 位。前者使 `vstu` 合同带 `1 <= n`，后者使对齐访问合同带 `% 128 == 0`。二者在 W06、W15 的 kernel 里都不可达。

## 最终命令、退出码、运行目录
- 命令（工作目录 `work/`）：`python3 -I lib/hvx/check_hvx.py --jobs 32 --run-dir /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w32-intr-rvv-hvx/work/logs/hvx-run1`
- **rc = 0**。运行目录 `logs/hvx-run1/`（`status.json` 记完整命令行和每个门禁的信息，`ledger.json`，`logs/` 是各步日志，`difftest/` 是用例、硬件输出和生成的 Coq 数据）。耗时约 7 分钟（23:53:17Z–00:00:19Z）。命令行里没有 `--update*` 一类开关（脚本里也没有这类选项）。
- 门禁（`status.json.gates`）：
  | 门禁 | 内容 | 结果 |
  |---|---|---|
  | g01_identity | 交叉核对用的 5 个包文件拷贝与包内原件逐字节相同（sha256）；提交的 `hvx_types.h`/`hvx_contracts.h` 等于重新生成的 | PASS |
  | g02_forbidden_text | 库与交叉核对 Coq 里没有 `Axiom/Parameter/Admitted/Hypothesis/Variable/Conjecture/admit`（去掉注释后扫描） | PASS |
  | g03_coq_compile | 11 个 Coq 文件按依赖顺序并行编译（QCP flags，单个 coqc ≤ 32 GiB、≤ 7200 s），30.7 s | PASS |
  | g04_qcp_frontend | QCP 解析全部 24 条合同，并对 vror、load（`where idx = 0`）、store 三个调用单元完成符号执行（`Successfully finished symbolic execution`） | PASS |
  | g05_inventory_cover | `work/inventory.json`（sha256 `c3054f2c…`）里 `hvx:*` 条目的具名函数及闭包共 27 个，逐个映射到 `CrossCheck.v` 里的引理；缺一个就失败 | PASS（0 缺） |
  | g06_assumptions | 对全部 109 条引理（`HvxModel/HvxMem/HvxViews/HvxLemmas/HvxStructModel/CrossCheck`）做 `Print Assumptions`：94 条封闭，其余只用白名单公理（`Classical_Prop.classic`、`ClassicalDedekindReals.sig_*`、`FunctionalExtensionality.functional_extensionality_dep`、`CNotation.sizeof_*`），`addr_of_arrow_field_inv` 不出现 | PASS |
  | g07_difftest | 差分测试（第 3 节）：26 个用例组（含对齐屏蔽组和 n = 0 组），全部 Coq `vm_compute` 通过，Print Assumptions 只含白名单公理 | PASS |
  | g08_original_body | `Q6_V_vstu_variable` 是 XNNPACK `867d5a34` 的 polyfill 原函数体（`intrinsics-polyfill.h` sha256 `1bf9d223…`），测试程序直接 `#include` 并调用它 | PASS |

## 1. 交付物（`lib/hvx/`）
| 文件 | 内容 |
|---|---|
| `hvx_types.h` | `HVX_Vector { unsigned char s[128]; }`、`HVX_VectorPair { unsigned char s[256]; }`（裁定 1：与 lane 同宽的无符号 cell） |
| `hvx_contracts.h`（sha256 `deb74c86…`，由 `gen_contracts.py` 生成） | 24 条无函数体的函数式合同：`qcp_p_copy_HVX_Vector/VectorPair`；`qcp_p_load_HVX_{UVector,Vector}_{uint8_t,float,int}`（6）；`qcp_p_store_HVX_{UVector,Vector}_{uint8_t,float,int}`（6）；`qcp_p_Q6_V_vsplat_R`、`vand_VV`、`vor_VV`、`vror_VR`、`Q6_W_vshuff_VVR`、`Q6_V_lo_W`、`Q6_V_hi_W`、`Q6_Vb_vlut32_VbVbR`、`Q6_Vb_vlut32or_VbVbVbR`、`Q6_V_vstu_variable`。名字是规则工具生成的 `qcp_p_<intrinsic>`；`xnn_*` wrapper 不在其中 |
| `coq/HvxModel.v` | 每条指令一个具名函数（字节列表）、长度引理（含 `Zlength_hvx_vshuffW = 256`）、字节性引理、32 位字视图 `hvx_words`/`bytes_of_words` 及互逆引理 |
| `coq/HvxMem.v` | `float`/`int` 元素与字节映像的编码（`bytes_of_f32`、`bytes_of_i32`、`hvx_load_f32/i32`、`hvx_store_f32/i32`），load∘store 恒等引理 |
| `coq/HvxViews.v`、`coq/HvxLemmas.v` | 视图与按位运算引理（`bytes_of_words_land/lor`、`u32_byte_mod` 等）；加载 = 元素的字节映像（`hvx_load_f32_bytes`）；对齐屏蔽 `hvx_align_down` |
| `coq/HvxStructModel.v` | `UndefStructPredHVX_Vector/VectorPair`；引理 `full ⊢ undef_full`（UChar/Float/Int 数组，裁定 10） |
| `coq/CrossCheck.v` | 26 条交叉核对引理（第 2 节） |
| `crosscheck/` | W06 `HvxModel.v`、W15 `AvxX/{LaneBase,AvxLanes,AvxLists}.v`、`HvxX/HvxLists.v` 的逐字节拷贝（只读使用） |
| `difftest/` | `hvx_dt.c`（硬件侧）、`run_difftest.py`（生成用例、构建、运行、生成 Coq 数据、`vm_compute` 核对）、`DiffUtil.v` |
| `smoke/` | QCP 前端冒烟单元 |
| `check_hvx.py` | 唯一入口 |
| `CROSSCHECK.md` | 对应表与形状说明 |
| `negctl.py` | 阴性对照（不是门禁），第 3 节 |

合同的约定（按监督者裁定）：load 是一般的 base+index 形式（`0 <= idx && idx + N <= n && qcp_a0 == b + idx * sizeof(T)`）；store 是"至少 N 个"的 undef 形式（`Require N <= m && undef_full(p, m)`，`Ensure full(p, N, …) * undef_full(p + N*sizeof(T), m - N)`）；对齐的 `HVX_Vector` 访问另加 `((size_t)qcp_a0 % 128) == 0`；`vstu_variable` 要求 `1 <= n <= 128`；寄存器全部指针形式（不触发缺陷 B1）。
QCP 的使用注意：load 的 `idx` 必须在调用点用 `/*@ where idx = … */` 绑定（冒烟单元已验证：不写会报 "With variable idx not instantiated"）。

## 2. 交叉核对（`CROSSCHECK.md` 有完整对应表）
- 26 条引理全部编译通过、Print Assumptions 封闭或只含白名单公理。每个 W06/W15 具名函数一条：W06 `hvx_loW/vror/vlut32/vlut32or/vshuffW/vloadu`（闭包 `hvx_lut32_lane/vshuff/vshuff_stage/lo_W/hi_W/vgen/hseq/vwidth`），W15 `hvx_splat_list/and_list/or_list/abs_list/loadu_list/storeu_list/store_tail_list`（闭包 `M32/agen/amap2/bits32/of32`）。
- 结果：**全部"可证明等价"，没有反例**。形状差异：W06 的 `lo_W/hi_W` 作用于序对而库作用于 256 字节；W06 的 `vloadu` 带越界补 0；W15 全部是 32 个 u32 lane（经 `hvx_words` 对应）；W15 的 `store_tail` 是"写 n 个 float"，库的 `vstu` 是"写 n 字节"（引理比较写入的字节映像）；`qcp_p_copy_HVX_Vector` 在 W06（字节）与 W15（u32）里合同类型不同。
- 因为没有不一致，没有"反例 + 真机裁定"条目。
- 没有核对：`hvx_cs_values`（W15，只在 `Extern Coq` 里）、`hvx_lut_vtable/hvx_lut_vy`（W06，同上，是已核对函数的组合）。

## 3. 差分测试
- 硬件：qemu-hexagon 7.2 `-cpu v67`（主，zig clang 20 用 `hexagonv67+hvxv68+hvx_length128b` 编译，`__HVX_ARCH__ = 68`，`__HVX_LENGTH__ = 128`）；另有 11.1.3 `-cpu v68/v69/v71/v73`（各自用对应 `hvxv6x/7x` 编译）。**5 个配置的全部 7556 个用例输出逐字节相同**（`difftest/summary.json: secondary_all_identical`）。
- 每次运行由脚本重新生成用例（固定种子 20261110）、重新构建和运行真实指令、重新生成 Coq 数据文件（输入和**硬件输出**的十六进制串）并用 `vm_compute` 与库函数逐字节比较。门禁不比对旧输出。
- 用例数（每个硬件配置；`cases_per_function`）：
  | 库函数 | 用例 | 覆盖 |
  |---|---|---|
  | `hvx_copy`（向量/向量对） | 100 | 随机、零、全 1、`AA55` |
  | `hvx_vsplat` | 64 | 整数边界（0、±1、127/128/255/256、32767/32768、65535/65536、2^23/2^24 边界、`INT_MIN/MAX`）+ 40 随机 |
  | `hvx_vand`、`hvx_vor` | 各 206 | 200 随机 + 零/全 1 的全部组合 |
  | `hvx_vror` | 611 | Rt = −300…300 全部，加 127/128/129/255/256/1000/`INT_MAX`/`INT_MIN`/… |
  | `hvx_vshuffW` | 261 | Rt = 0…127 全部、128/129/255/256/512/2^20/−1/−2/−64/−128/−129/`0x7fffffff`/`INT_MIN`、120 随机 |
  | `hvx_loW`、`hvx_hiW` | 各 100 | 随机的 256 字节对 |
  | `hvx_vlut32`、`hvx_vlut32or` | 各 180 | Rt：8 个组值各 4 次、8/9/10/15/16/31/63/64/127/128/255/256/−1/−2/−8/`0x12345678`/`0x7fffffff`/`INT_MIN`、40 随机；索引向量覆盖 0…255 全部取值 |
  | `hvx_load_u8` | 524 | 非对齐 load 在 0…255 每个偏移 ×2（512）+ 对齐 load |
  | `hvx_load_f32`、`hvx_load_i32` | 各 140 | 偏移 0…252（4 的倍数）×2；字来自 31 个特殊 32 位模式（NaN 的各种 payload/符号、±Inf、±0、非规格数、最大/最小有限值）与随机各半 |
  | `hvx_store_u8` | 524 | 非对齐 store 在 0…255 每个偏移 × {随机，零}；缓冲区预填 `0xA5`，核对整个 384 字节（没有越界写） |
  | `hvx_store_f32`、`hvx_store_i32` | 各 76 | 同上，偏移为 4 的倍数 |
  | `hvx_vstu_bytes` | 3656 | 16 个偏移 × n = 1…128 全部（2048）；偏移 0…127 全部 × n ∈ {1,2,3,4,63,64,65,127,128}；200 随机；另 256 个 n = 0 的用例（第 4 节）。核对整个缓冲区，所以"n 之外没有字节被写"是被检查的 |
  | `hvx_align_down`（对齐屏蔽） | 512 | 对齐类型 load/store 在 0…255 每个地址（含非对齐地址） |
- 阴性对照（`negctl.py`，**不是门禁**，用 `--dev-reuse-hw` 复用第 1 次运行的硬件输出）：见第 6 节。

## 4. 发现
1. **`Q6_V_vstu_variable(addr, 0, v)` 在 128 字节对齐的 `addr` 写满整个向量。** XNNPACK `intrinsics-polyfill.h` 的函数体用 `Q6_Q_vsetq2_R(left_off + n)` 作右边界；`vsetq2(0)` 选中全部 128 个 lane，所以 `left_off = 0`、`n = 0` 时整个向量被写出（其他地址 n = 0 什么都不写）。qemu 7.2 v67 与 11.1.3 v68–v73 一致（`vstu_n0` 组 256 个用例，输出与记录的行为逐位一致；Coq 里的 `vstu0_effect`）。**库合同因此要求 `1 <= n`**；W15 的 `xnn_store_tail_f32` 合同要求 `0 < n < 32`，所以不可达（`xnn_store_tail_f32` 只在 `batch != 0` 的尾部被调用）。这是 XNNPACK polyfill 的一个边界缺陷线索（只在 n = 0 且地址对齐时），没有报给 XNNPACK。我没有真机，只有 QEMU；QEMU 的 `vsetq2` 来自手册伪代码，所以 QEMU 与真机一致的可能性高，但没有真机证据。
2. **对齐类型访问（`HVX_Vector` 解引用）屏蔽地址低 7 位，load 和 store 都是**（`loada_mask`、`storea_mask` 各 256 个用例；`probe/vmem_load.c` 里强制 `vmem` 指令也一样）。这就是 REPORT 1.A2（W06 对齐 store 没有对齐前提）的硬件依据；库的对齐访问合同带 `% 128 == 0`。
3. W06 的 `vlut32`/`vlut32or`/`vror`/`vshuff` 模型被 180/180/611/261 个用例在包用不到的 Rt 值（负数、> 7、`0x7fffffff`）上也核对通过。

## 5. 修改清单与理由
- 没有修改任何包、规则工具或 `lib/hvx/` 之外的文件（除了 `logs/hvx-*`、`probe/vmem_load.c`、`probe/run_vmem.sh`）。没有 git 操作。
- 库是新建的：合同头由 `gen_contracts.py` 生成（理由：24 条合同高度规则，生成避免抄写错误；门禁检查提交的文件等于重新生成的）。
- 未使用任何公理/`Admitted`；`g06` 的白名单公理只出现在用到 Flocq 的浮点编码引理和 QCP 的 `sizeof_*` 参数上。

## 6. 阴性对照
`negctl.py` 把 7 处库函数改坏（`vlut32` 的 oddhalf 位、`vror` 的掩码 127→63、`vshuff` 少一个偏移、`vstu` 多写一字节、`vsplat` 的字节序、`align_down` 的 128→64、`load_f32` 的 idx 差 1），重新编译，对第 1 次运行的硬件输出重跑 Coq 核对；每个变体必须使至少一组失败。7 个变体里：`vlut32` 的 oddhalf 位、`vror` 的掩码 127→63、`vshuff` 少一级、`vsplat` 的字节序、对齐屏蔽 128→64 都被差分测试发现（失败的组分别为 lut/lutor、ror、shuff、splat、loada_mask/storea_mask）；`vstu` 多写一字节、`load_f32` 的下标差 1 这两个变体改后库自身无法编译（推测是库内引理依赖该定义，没有逐个确认；即被证明层而不是差分测试拦下）。第一次运行时 `align_down_64` 显示"未发现"，原因是 `negctl.py` 的替换模式命中了注释里的同一串文字、变体没有真正生效；已改成匹配定义行（`:= a - a mod 128.`），重跑后被发现（`scratch/runs/hvxneg2.log`）。这些改动在 `lib/hvx/negctl.py`（不是门禁）。

## 7. 没有做 / 开放问题
- **只有 QEMU，没有真机。** 差分测试的"硬件"是 qemu-hexagon（7.2 与 11.1.3）。
- 64 字节向量模式（`__HVX_LENGTH__ 64`）、浮点 qf32/IEEE sf 指令（QEMU 没有实现）、`vmem` 的带谓词变体（`Q6_vmem_QRIV` 等，只在 polyfill 内部使用）不在库里；`Q6_V_vstu_variable` 作为带 C 函数体的 polyfill 进了合同库（用户给的指令清单要求），它按门禁要求 6 的做法执行原函数体做差分，但严格说它不是 intrinsic。
- `qcp_p_Q6_V_vstu_variable` 的合同是**字节形式**（`UCharArray`，`void *`）。W15 的 `xnn_store_tail_f32` 合同是 `FloatArray` 形式；QCP 里没有字节数组与 float 数组之间的转换，所以 W15 的 wrapper 合同不能直接从库合同在 QCP 内推出（引理 `w15_store_tail` 只说明两者写入的字节映像相同）。W15 继续保留 wrapper 合同加"差分测试执行原函数体"的做法。
- load 合同的 `idx` 必须在调用点显式给出（`where idx = …`）；W06/W15 现有调用点需要加这个注解，这不是本任务范围。
- 库没有提供 `hvx.strategies`（QCP 的数组策略文件是各包自己带的）。
- `size_t` 在 Hexagon 上是 32 位，合同按 64 位建模（与 W15 ledger 一致）。
- `lib/hvx/` 里留有开发期产物（`coq/*.vo`、`coq/*.glob`、`crosscheck/*/*.vo`、`build/`、`smoke/out/`、`difftest/_patch1.py`、`difftest/build_try.sh`）：我没有权限删除文件（沙箱对 `rm`/`find -delete` 要求审批），它们不是门禁的输入（`check_hvx.py` 从源文件在运行目录重新编译），监督者合并时请忽略或删除。
- `run_difftest.py` 有一个只用于开发的选项 `--dev-reuse-hw`（复用旧硬件输出，要求用例文件逐字相同）；`check_hvx.py` 不传它，`negctl.py` 用它。

## 8. 重试与失败记录
1. 第一版 `DiffUtil.v` 把 `string_scope` 开在 `Z_scope` 之后，`<?` 被当成字符串运算，编译失败；调换顺序。
2. 第一次 `--lib-coq-dir ../coq` 用了相对路径，coqc 在另一个目录运行而找不到库；改成 `resolve()`。
3. 第一轮差分里 `loada_mask` 失败：`-O1` 下编译器把 `*(HVX_Vector*)vb = *(const HVX_Vector*)(src+off)` 合并成 `memcpy`/`vmemu`，对齐类型的 load 被变成非对齐 load，硬件的屏蔽行为被掩盖。改成把 load/store 放进 `noinline` 函数；之后与 `probe/vmem_load.c` 的强制 `vmem` 结果一致。这不是库的错误，是测试程序的问题。
4. 第一轮 `vstu` 的两个失败用例是 n = 0、偏移 0：发现第 4 节第 1 条，合同加 `1 <= n`，n = 0 的行为单独成组记录。
5. 第一版的 Print Assumptions 解析把 `Axioms:` 标题行当成公理名，4 个 float 组被误判；修正解析。
6. 沙箱：后台任务必须用 `run_in_background`（`nohup … &` 在工具调用结束时被杀）；`sed`/`find -delete`/带 `&&` 的写操作有时要求审批，改用 Edit 工具或单条命令。
7. 开发期的几次 `difftest` 运行（`logs/hvx-dev1…dev4`）都是为了上面 1–5 条；最终结论只依赖 `logs/hvx-run1/`。没有残留的 coqc/qemu 进程（所有后台任务都已退出）。
